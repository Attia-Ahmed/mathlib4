/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

/-!
# Polymorphisms of constraint languages and primitive positive definability

We set up the relational constraint satisfaction problem (CSP) over a domain `α` and prove the
Galois connection between polymorphisms and primitive positive (pp) definability.

## Main definitions

* `CSP.Relation α k`, `CSP.Operation α m`, `CSP.ConstraintLanguage α`: relations, operations and
  constraint languages (sets of relations of possibly different arities) on `α`.
* `CSP.Preserves f R`: the operation `f` preserves the relation `R`.
* `CSP.polymorphisms Γ m`, `CSP.invariants F k`: the two sides of the Galois connection.
* `CSP.Constraint`, `CSP.Instance`, `CSP.Instance.Satisfiable`, `CSP.satisfiableInstances`:
  instances of `CSP(Γ)` and their yes-instances.
* `CSP.PPFormula`, `CSP.PPDefinable Γ R`: primitive positive formulas and pp-definability.

## Main results

* `CSP.comp_mem_polymorphisms`, `CSP.proj_mem_polymorphisms`: polymorphisms form a clone.
* `CSP.preserves_of_ppDefinable`: pp-definable relations are preserved by all polymorphisms.
* `CSP.ppDefinable_iff_mem_invariants_polymorphisms`: over a finite domain, a relation is
  pp-definable from `Γ` iff it is preserved by all polymorphisms of `Γ` (Geiger 1968;
  Bodnarchuk–Kaluzhnin–Kotov–Romov 1969).

## Implementation notes

* Operations have every arity `m : ℕ`, including `m = 0` (constants); this is needed for the
  Galois connection to hold for the empty relation.
* pp-formulas have no separate equality atoms: the free-variable map `PPFormula.free` may be
  non-injective, which expresses equalities among free variables.
* The general-valued analogue lives in `Mathlib/Combinatorics/Optimization/ValuedCSP.lean`.

## References

* [T. J. Schaefer, *The complexity of satisfiability problems*][Schaefer1978]
* [E. Böhler, N. Creignou, S. Reith, H. Vollmer, *Playing with Boolean blocks, part I: Post's
  lattice with applications to complexity theory*][BoehlerCreignouReithVollmer2003]
* [H. Chen, *A rendezvous of logic, complexity, and algebra*][Chen2009]
* [D. Geiger, *Closed systems of functions and predicates*][Geiger1968]
* [V. G. Bodnarchuk, L. A. Kaluzhnin, V. N. Kotov, B. A. Romov, *Galois theory for Post
  algebras*][BodnarchukKaluzhninKotovRomov1969]
-/

@[expose] public section

namespace CSP

variable {α : Type*}

/-! ### Relations, operations, instances -/

/-- A relation of arity `k` on the domain `α`. -/
abbrev Relation (α : Type*) (k : ℕ) := Set (Fin k → α)

/-- A constraint language: a set of relations, each tagged with its arity. -/
abbrev ConstraintLanguage (α : Type*) := Set (Σ k : ℕ, Relation α k)

/-- An operation of arity `m` on the domain `α`. -/
abbrev Operation (α : Type*) (m : ℕ) := (Fin m → α) → α

/-- `f` preserves `R`: applying `f` coordinatewise to any `m` tuples of `R` gives a tuple
of `R`. Here `t j` is the `j`-th tuple and `t j i` its `i`-th coordinate. -/
def Preserves {m k : ℕ} (f : Operation α m) (R : Relation α k) : Prop :=
  ∀ t : Fin m → Fin k → α, (∀ j, t j ∈ R) → (fun i => f (fun j => t j i)) ∈ R

/-- `polymorphisms Γ m`: the `m`-ary polymorphisms of `Γ`. -/
def polymorphisms (Γ : ConstraintLanguage α) (m : ℕ) : Set (Operation α m) :=
    {f | ∀ R ∈ Γ, Preserves f R.2}

/-- `invariants F k`: the `k`-ary relations preserved by every operation of `F`. -/
def invariants (F : ∀ m, Set (Operation α m)) (k : ℕ) : Set (Relation α k) :=
  {R | ∀ m, ∀ f ∈ F m, Preserves f R}

/-- A constraint of a CSP instance over `Γ` on `n` variables: a relation of `Γ` and a
scope (which variable sits in each coordinate; repetitions allowed). -/
structure Constraint (Γ : ConstraintLanguage α) (n : ℕ) where
  /-- The relation of the constraint, with its arity. -/
  rel : Σ k : ℕ, Relation α k
  /-- The relation belongs to the language. -/
  mem : rel ∈ Γ
  /-- The variable sitting in each coordinate of the relation. -/
  scope : Fin rel.1 → Fin n

/-- An assignment satisfies a constraint. -/
def Constraint.Holds {Γ : ConstraintLanguage α} {n : ℕ} (c : Constraint Γ n)
    (a : Fin n → α) : Prop :=
  a ∘ c.scope ∈ c.rel.2

/-- An instance of CSP(Γ): `n` variables and a finite list of constraints. -/
structure Instance (Γ : ConstraintLanguage α) where
  /-- The number of variables. -/
  n : ℕ
  /-- The list of constraints. -/
  cs : List (Constraint Γ n)

namespace Instance

variable {Γ : ConstraintLanguage α}

/-- `a` satisfies every constraint of `I`. -/
def Satisfies (I : Instance Γ) (a : Fin I.n → α) : Prop := ∀ c ∈ I.cs, c.Holds a

/-- `I` has a satisfying assignment. -/
def Satisfiable (I : Instance Γ) : Prop := ∃ a, I.Satisfies a

/-- Size of an instance: number of variables plus, for each constraint, its arity plus one. -/
def size (I : Instance Γ) : ℕ := I.n + (I.cs.map fun c => c.rel.1 + 1).sum

end Instance

/-- The decision problem CSP(Γ), as the set of its yes-instances. -/
def satisfiableInstances (Γ : ConstraintLanguage α) : Set (Instance Γ) := {I | I.Satisfiable}

/-- A primitive positive formula over `Γ` with `k` free variables: a CSP instance (the
conjunction of atoms, all of whose variables are existentially quantified) together with the
map sending free variable `i` to a variable of the body. -/
structure PPFormula (Γ : ConstraintLanguage α) (k : ℕ) where
  /-- The quantifier-free part: a conjunction of atoms. -/
  body : Instance Γ
  /-- The variable of the body representing each free variable. -/
  free : Fin k → Fin body.n

/-- The relation defined by a pp-formula. -/
def PPFormula.denote {Γ : ConstraintLanguage α} {k : ℕ} (φ : PPFormula Γ k) : Relation α k :=
  {x | ∃ a, φ.body.Satisfies a ∧ x = a ∘ φ.free}

/-- `R` is pp-definable from `Γ`. -/
def PPDefinable (Γ : ConstraintLanguage α) {k : ℕ} (R : Relation α k) : Prop :=
  ∃ φ : PPFormula Γ k, φ.denote = R

/-- `f` is a projection. -/
def IsProjection {m : ℕ} (f : Operation α m) : Prop := ∃ i, ∀ x, f x = x i

/-- `f` is idempotent: `f (b, …, b) = b`. -/
def IsIdempotent {m : ℕ} (f : Operation α m) : Prop := ∀ b, f (fun _ => b) = b

/-- Binary equality. -/
def eqRel : Σ k : ℕ, Relation α k := ⟨2, {x | x 0 = x 1}⟩

/-! ### Polymorphisms form a clone -/

/-- Projections are polymorphisms of every language. -/
theorem proj_mem_polymorphisms (Γ : ConstraintLanguage α) {m : ℕ} (i : Fin m) :
    (fun x : Fin m → α => x i) ∈ polymorphisms Γ m := by
  intro R _ t ht
  exact ht i

/-- Polymorphisms are closed under composition, so the polymorphisms form a clone. -/
theorem comp_mem_polymorphisms {Γ : ConstraintLanguage α} {m n : ℕ} {f : Operation α m}
    (hf : f ∈ polymorphisms Γ m) {g : Fin m → Operation α n}
    (hg : ∀ j, g j ∈ polymorphisms Γ n) : (fun x => f (fun j => g j x)) ∈ polymorphisms Γ n := by
  intro R hR t ht
  exact hf R hR (fun j i => g j (fun l => t l i)) (fun j => hg j R hR t ht)

/-! ### The Galois connection between `polymorphisms` and `invariants` -/

/-- Every relation of `Γ` is pp-definable from `Γ`. -/
theorem ppDefinable_of_mem {Γ : ConstraintLanguage α} {k : ℕ} {R : Relation α k}
    (h : (⟨k, R⟩ : Σ k : ℕ, Relation α k) ∈ Γ) : PPDefinable Γ R := by
  refine ⟨⟨⟨k, [⟨⟨k, R⟩, h, id⟩]⟩, id⟩, ?_⟩
  ext x
  simp [PPFormula.denote, Instance.Satisfies, Constraint.Holds]

/-- Easy direction of the Galois connection: pp-definable relations are preserved by all
polymorphisms. -/
theorem preserves_of_ppDefinable {Γ : ConstraintLanguage α} {k : ℕ} {R : Relation α k}
    (hR : PPDefinable Γ R)
    {m : ℕ} {f : Operation α m} (hf : f ∈ polymorphisms Γ m) : Preserves f R := by
  obtain ⟨φ, rfl⟩ := hR
  intro t ht
  have ht' : ∀ j, ∃ a, φ.body.Satisfies a ∧ t j = a ∘ φ.free := ht
  choose a ha hta using ht'
  refine ⟨fun v => f (fun j => a j v), ?_, ?_⟩
  · intro c hc
    exact hf c.rel c.mem (fun j => a j ∘ c.scope) (fun j => ha j c hc)
  · funext i
    simp [hta]

/-- pp-definable relations are closed under taking minors (projection, permutation,
identification of coordinates). -/
theorem ppDefinable_comp {Γ : ConstraintLanguage α} {N k : ℕ} {S : Relation α N}
    (hS : PPDefinable Γ S)
    (π : Fin k → Fin N) : PPDefinable Γ {x | ∃ y ∈ S, x = y ∘ π} := by
  obtain ⟨φ, rfl⟩ := hS
  refine ⟨⟨φ.body, φ.free ∘ π⟩, ?_⟩
  ext x
  simp only [PPFormula.denote, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ∘ φ.free, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩

/-- The heart of the Galois connection. The `m`-ary polymorphisms of `Γ`, viewed
as a relation of arity `|α| ^ m` (one coordinate per column pattern `Fin m → α`), are
pp-definable from `Γ`.

Proof idea: `f ∈ polymorphisms Γ m` iff for every `S ∈ Γ` and every `t : Fin m → S`, the tuple
`i ↦ f (column i of t)` lies in `S`; each pair `(S, t)` is one atom on the `|α| ^ m` variables.
There may be infinitely many pairs (if `Γ` is infinite), but there are only finitely many
relations of arity `|α| ^ m`, so a finite sub-conjunction defines the same relation (take a
finite set of atoms whose conjunction is minimal). Arity `m = 0` is included. -/
theorem ppDefinable_polymorphisms_relation [Fintype α] (Γ : ConstraintLanguage α)
    (m : ℕ) :
    PPDefinable Γ {y : Fin (Fintype.card (Fin m → α)) → α |
      y ∘ Fintype.equivFin (Fin m → α) ∈ polymorphisms Γ m} := by
  classical
  let e := Fintype.equivFin (Fin m → α)
  let C : Constraint Γ (Fintype.card (Fin m → α)) → Prop := fun c =>
    ∃ t : Fin m → Fin c.rel.1 → α, (∀ j, t j ∈ c.rel.2) ∧ c.scope = fun i => e (fun j => t j i)
  let g : Set (Fin (Fintype.card (Fin m → α)) → α) →
      Option (Constraint Γ (Fintype.card (Fin m → α))) := fun T =>
    if h : ∃ c, C c ∧ {y | c.Holds y} = T then some (Classical.choose h) else none
  let L : List (Constraint Γ (Fintype.card (Fin m → α))) :=
    (Finset.univ : Finset (Set (Fin (Fintype.card (Fin m → α)) → α))).toList.filterMap g
  have hL : ∀ c ∈ L, C c := by
    intro c hc
    obtain ⟨T, -, hT⟩ := List.mem_filterMap.1 hc
    simp only [g] at hT
    split_ifs at hT with h
    · cases hT
      exact (Classical.choose_spec h).1
  have hL2 : ∀ c, C c → ∃ c' ∈ L, ∀ y, c'.Holds y ↔ c.Holds y := by
    intro c hc
    have h : ∃ c', C c' ∧ {y | c'.Holds y} = {y | c.Holds y} := ⟨c, hc, rfl⟩
    refine ⟨Classical.choose h, List.mem_filterMap.2 ⟨{y | c.Holds y}, by simp, ?_⟩, ?_⟩
    · simp only [g, dite_eq_left, h]
    · intro y
      have := (Classical.choose_spec h).2
      exact Set.ext_iff.1 this y
  have key : ∀ x : Fin (Fintype.card (Fin m → α)) → α,
      (∀ c, C c → c.Holds x) ↔ x ∘ e ∈ polymorphisms Γ m := by
    intro x
    constructor
    · intro hx R hR t ht
      exact hx ⟨R, hR, fun i => e (fun j => t j i)⟩ ⟨t, ht, rfl⟩
    · rintro hx ⟨R, hR, sc⟩ ⟨t, ht, hsc⟩
      simp only at t ht hsc
      subst hsc
      exact hx R hR t ht
  refine ⟨⟨⟨Fintype.card (Fin m → α), L⟩, id⟩, ?_⟩
  ext x
  simp only [PPFormula.denote, Instance.Satisfies, Set.mem_ofPred_eq, Function.comp_id,
    exists_eq_right']
  rw [← key]
  constructor
  · intro hx c hc
    obtain ⟨c', hc', hcc⟩ := hL2 c hc
    exact (hcc x).1 (hx c' hc')
  · intro hx c hc
    exact hx c (hL c hc)

/-- Hard direction of the Galois connection (Geiger 1968; Bodnarchuk–Kaluzhnin–Kotov–Romov
1969), from `ppDefinable_polymorphisms_relation`: a relation preserved by all polymorphisms is
pp-definable.
Proof: enumerate `R = {r_0, …, r_{m-1}}`; then `R` is the image of `polymorphisms Γ m` under
`f ↦ (i ↦ f (column i))`. -/
theorem ppDefinable_of_mem_invariants_polymorphisms [Finite α] {Γ : ConstraintLanguage α} {k : ℕ}
    {R : Relation α k}
    (hR : R ∈ invariants (polymorphisms Γ) k) : PPDefinable Γ R := by
  classical
  have := Fintype.ofFinite α
  let m := Fintype.card R
  let r : Fin m ≃ R := (Fintype.equivFin R).symm
  let e := Fintype.equivFin (Fin m → α)
  let π : Fin k → Fin (Fintype.card (Fin m → α)) := fun i => e (fun j => (r j : Fin k → α) i)
  convert ppDefinable_comp (ppDefinable_polymorphisms_relation Γ m) π using 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    refine ⟨fun l => (e.symm l) (r.symm ⟨x, hx⟩), ?_, ?_⟩
    · have : ((fun l => (e.symm l) (r.symm ⟨x, hx⟩)) ∘ e) = fun c => c (r.symm ⟨x, hx⟩) := by
        funext c
        simp
      rw [this]
      exact proj_mem_polymorphisms Γ _
    · funext i
      simp [π]
  · rintro ⟨y, hy, rfl⟩
    exact hR m _ hy (fun j => (r j : Fin k → α)) (fun j => (r j).property)

/-- The Galois connection `invariants (polymorphisms Γ) = ⟨Γ⟩_pp`. -/
theorem ppDefinable_iff_mem_invariants_polymorphisms [Finite α] {Γ : ConstraintLanguage α}
    {k : ℕ} {R : Relation α k} :
    PPDefinable Γ R ↔ R ∈ invariants (polymorphisms Γ) k :=
  ⟨fun h _ _ hf => preserves_of_ppDefinable h hf, ppDefinable_of_mem_invariants_polymorphisms⟩

end CSP
