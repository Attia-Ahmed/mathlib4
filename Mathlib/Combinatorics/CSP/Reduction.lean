/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.CSP.Polymorphism
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Gadget reductions between constraint satisfaction problems

If every relation of a finite constraint language `Δ` is pp-definable from `Γ`, then instances
of `CSP(Δ)` translate, constraint by constraint, into instances of `CSP(Γ)` with the same
satisfiability and linearly bounded size.

## Main definitions

* `CSP.eqRel`-constraints are used as glue (`CSP.gadgetAppend`, `CSP.gadgetBuild`).

## Main results

* `CSP.gadget_reduction`: translation of `CSP(Δ)` into `CSP(Γ ∪ {=})` with linear size bound.
* `CSP.exists_eqRel_elim`: equality constraints can be eliminated without increasing the size.

No machine model is used: a reduction is a map of instances preserving satisfiability, together
with a size bound.

## References

* [T. J. Schaefer, *The complexity of satisfiability problems*][Schaefer1978]
* [E. Böhler, N. Creignou, S. Reith, H. Vollmer, *Playing with Boolean blocks, part I: Post's
  lattice with applications to complexity theory*][BoehlerCreignouReithVollmer2003]
* [H. Chen, *A rendezvous of logic, complexity, and algebra*][Chen2009]
-/

@[expose] public section

namespace CSP

variable {α : Type*}

/-! ### Gadgets -/

/-- An equality constraint `u = v`. -/
def gadgetEqCons {Γ : ConstraintLanguage α} {n : ℕ} (u v : Fin n) : Constraint (insert eqRel Γ) n :=
  ⟨eqRel, Set.mem_insert _ _, ![u, v]⟩

theorem gadgetEqCons_holds {Γ : ConstraintLanguage α} {n : ℕ} (u v : Fin n) (a : Fin n → α) :
    (gadgetEqCons (Γ := Γ) u v).Holds a ↔ a u = a v := Iff.rfl

/-- Constraints of `gadgetAppend`: the old ones, a fresh copy of the body of `φ`, and the
links `s i = free i`. -/
def gadgetCs {Γ : ConstraintLanguage α} (K : Instance (insert eqRel Γ)) {k : ℕ} (φ : PPFormula Γ k)
    (s : Fin k → Fin K.n) : List (Constraint (insert eqRel Γ) (K.n + φ.body.n)) :=
  K.cs.map (fun c => ⟨c.rel, c.mem, Fin.castAdd φ.body.n ∘ c.scope⟩) ++
    (φ.body.cs.map (fun c => ⟨c.rel, Set.mem_insert_of_mem _ c.mem, Fin.natAdd K.n ∘ c.scope⟩) ++
      List.ofFn (fun i => gadgetEqCons (Fin.castAdd φ.body.n (s i)) (Fin.natAdd K.n (φ.free i))))

/-- Append a fresh copy of the body of `φ` to `K`, linking free variable `i` to `s i`. -/
def gadgetAppend {Γ : ConstraintLanguage α} (K : Instance (insert eqRel Γ)) {k : ℕ}
    (φ : PPFormula Γ k)
    (s : Fin k → Fin K.n) : Instance (insert eqRel Γ) :=
  ⟨K.n + φ.body.n, gadgetCs K φ s⟩

theorem gadgetAppend_satisfies {Γ : ConstraintLanguage α} (K : Instance (insert eqRel Γ)) {k : ℕ}
    (φ : PPFormula Γ k) (s : Fin k → Fin K.n) (b : Fin (K.n + φ.body.n) → α) :
    (gadgetAppend K φ s).Satisfies b ↔ K.Satisfies (b ∘ Fin.castAdd φ.body.n) ∧
      φ.body.Satisfies (b ∘ Fin.natAdd K.n) ∧
      ∀ i, b (Fin.castAdd φ.body.n (s i)) = b (Fin.natAdd K.n (φ.free i)) := by
  change (∀ c ∈ gadgetCs K φ s, c.Holds b) ↔ _
  simp only [gadgetCs, List.mem_append, List.mem_map, List.mem_ofFn]
  constructor
  · intro h
    exact ⟨fun c hc => h _ (Or.inl ⟨c, hc, rfl⟩), fun c hc => h _ (Or.inr (Or.inl ⟨c, hc, rfl⟩)),
      fun i => (gadgetEqCons_holds _ _ _).1 (h _ (Or.inr (Or.inr ⟨i, rfl⟩)))⟩
  · rintro ⟨h1, h2, h3⟩ c (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ | ⟨i, rfl⟩)
    · exact h1 c' hc'
    · exact h2 c' hc'
    · exact (gadgetEqCons_holds _ _ _).2 (h3 i)

theorem gadgetAppend_exists {Γ : ConstraintLanguage α} (K : Instance (insert eqRel Γ)) {k : ℕ}
    (φ : PPFormula Γ k) (s : Fin k → Fin K.n) (P : (Fin K.n → α) → Prop) :
    (∃ b, (gadgetAppend K φ s).Satisfies b ∧ P (b ∘ Fin.castAdd φ.body.n)) ↔
      ∃ b0, K.Satisfies b0 ∧ P b0 ∧ b0 ∘ s ∈ φ.denote := by
  constructor
  · rintro ⟨b, hb, hP⟩
    obtain ⟨h1, h2, h3⟩ := (gadgetAppend_satisfies K φ s b).1 hb
    exact ⟨_, h1, hP, b ∘ Fin.natAdd K.n, h2, funext h3⟩
  · rintro ⟨b0, h1, hP, a, ha, hs⟩
    have e1 : Fin.append b0 a ∘ Fin.castAdd φ.body.n = b0 :=
      funext fun i => Fin.append_left b0 a i
    have e2 : Fin.append b0 a ∘ Fin.natAdd K.n = a := funext fun i => Fin.append_right b0 a i
    refine ⟨Fin.append b0 a, (gadgetAppend_satisfies K φ s _).2 ?_, (congrArg P e1).mpr hP⟩
    rw [e1, e2]
    refine ⟨h1, ha, fun i => ?_⟩
    simp only [Fin.append_left, Fin.append_right]
    exact congrFun hs i

theorem gadgetAppend_size {Γ : ConstraintLanguage α} (K : Instance (insert eqRel Γ)) {k : ℕ}
    (φ : PPFormula Γ k) (s : Fin k → Fin K.n) :
    (gadgetAppend K φ s).size = K.size + φ.body.size + 3 * k := by
  change K.n + φ.body.n + ((gadgetCs K φ s).map fun c => c.rel.1 + 1).sum = _
  simp only [gadgetCs, List.map_append, List.sum_append, List.map_map, List.map_ofFn,
    Instance.size]
  have h3 : (List.ofFn ((fun c : Constraint (insert eqRel Γ) (K.n + φ.body.n) => c.rel.1 + 1) ∘
      fun i => gadgetEqCons (Fin.castAdd φ.body.n (s i)) (Fin.natAdd K.n (φ.free i)))).sum =
      3 * k := by
    simp [List.sum_ofFn, gadgetEqCons, eqRel, mul_comm]
  rw [h3]
  simp only [Function.comp_def]
  ring

/-- Translate the constraint list of an instance of CSP(Δ), gadget by gadget. -/
def gadgetBuild {Γ Δ : ConstraintLanguage α} (φ : ∀ R ∈ Δ, PPFormula Γ R.1) (n : ℕ) :
    List (Constraint Δ n) → Σ K : Instance (insert eqRel Γ), (Fin n → Fin K.n)
  | [] => ⟨⟨n, []⟩, id⟩
  | c :: L => ⟨gadgetAppend (gadgetBuild φ n L).1 (φ c.rel c.mem)
      ((gadgetBuild φ n L).2 ∘ c.scope), Fin.castAdd _ ∘ (gadgetBuild φ n L).2⟩

theorem gadgetBuild_spec {Γ Δ : ConstraintLanguage α} (φ : ∀ R ∈ Δ, PPFormula Γ R.1)
    (hφ : ∀ R (hR : R ∈ Δ), (φ R hR).denote = R.2) (n : ℕ) (L : List (Constraint Δ n))
    (a : Fin n → α) :
    (∃ b, (gadgetBuild φ n L).1.Satisfies b ∧ b ∘ (gadgetBuild φ n L).2 = a) ↔
      ∀ c ∈ L, c.Holds a := by
  induction L generalizing a with
  | nil =>
    simp only [gadgetBuild, List.not_mem_nil, false_implies, implies_true, iff_true]
    exact ⟨a, fun c hc => by simp at hc, rfl⟩
  | cons c L ih =>
    refine (gadgetAppend_exists _ _ _ (fun b0 => b0 ∘ (gadgetBuild φ n L).2 = a)).trans ?_
    rw [hφ, List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨b0, h1, rfl, h3⟩
      exact ⟨h3, b0, h1, rfl⟩
    · rintro ⟨h3, b0, h1, rfl⟩
      exact ⟨b0, h1, rfl, h3⟩

theorem gadgetBuild_size {Γ Δ : ConstraintLanguage α} (φ : ∀ R ∈ Δ, PPFormula Γ R.1) (D : ℕ)
    (hD : ∀ R (hR : R ∈ Δ), (φ R hR).body.size ≤ D) (n : ℕ) (L : List (Constraint Δ n)) :
    (gadgetBuild φ n L).1.size ≤ n + (D + 3) * (L.map fun c => c.rel.1 + 1).sum := by
  induction L with
  | nil => simp [gadgetBuild, Instance.size]
  | cons c L ih =>
    simp only [gadgetBuild, gadgetAppend_size, List.map_cons, List.sum_cons]
    have := hD c.rel c.mem
    nlinarith

/-- Gadget lemma: if every relation of a finite language `Δ` is pp-definable from
`Γ`, instances of CSP(Δ) translate to instances of CSP(Γ ∪ {=}) with the same satisfiability
and size linear in the original size. Construction: for each constraint `(R, s)` of `I`, take
a fresh copy of the body of a chosen pp-formula for `R` and add the equality constraints
`s i = free i`; `C` bounds the size of the chosen formulas (finitely many since `Δ` is
finite). The map `T` is uniform (constraint by constraint), so it is computable in polynomial
time in any reasonable machine model (not formalized here). -/
theorem gadget_reduction {Γ Δ : ConstraintLanguage α} (hΔ : Δ.Finite)
    (h : ∀ R ∈ Δ, PPDefinable Γ R.2) :
    ∃ C : ℕ, ∃ T : Instance Δ → Instance (insert eqRel Γ), ∀ I : Instance Δ,
      ((T I).Satisfiable ↔ I.Satisfiable) ∧ (T I).size ≤ C * I.size := by
  classical
  choose φ hφ using h
  obtain ⟨D, hD⟩ : ∃ D, ∀ R (hR : R ∈ Δ), (φ R hR).body.size ≤ D := by
    refine ⟨hΔ.toFinset.sup fun R => if hR : R ∈ Δ then (φ R hR).body.size else 0,
      fun R hR => ?_⟩
    have := Finset.le_sup (f := fun R => if hR : R ∈ Δ then (φ R hR).body.size else 0)
      (hΔ.mem_toFinset.2 hR)
    simpa [hR] using this
  refine ⟨D + 3, fun I => (gadgetBuild φ I.n I.cs).1, fun I => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨b, hb⟩
      exact ⟨_, (gadgetBuild_spec φ hφ I.n I.cs _).1 ⟨b, hb, rfl⟩⟩
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb, -⟩ := (gadgetBuild_spec φ hφ I.n I.cs a).2 ha
      exact ⟨b, hb⟩
  · calc _ ≤ I.n + (D + 3) * (I.cs.map fun c => c.rel.1 + 1).sum :=
          gadgetBuild_size φ D hD _ _
      _ ≤ (D + 3) * I.size := by
          simp only [Instance.size]
          nlinarith

/-! ### Elimination of equality constraints -/

theorem eqElim_sum_filterMap_le {β γ : Type*} (l : List β) (f : β → Option γ) (g : β → ℕ)
    (h : γ → ℕ) (hfg : ∀ a b, f a = some b → h b ≤ g a) :
    ((l.filterMap f).map h).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases hfa : f a with _ | b
    · simp only [List.filterMap_cons, hfa, List.map_cons, List.sum_cons]
      omega
    · simp only [List.filterMap_cons, hfa, List.map_cons, List.sum_cons]
      have := hfg a b hfa
      omega

theorem eqElim_eq_of_not_mem {Γ : ConstraintLanguage α} {n : ℕ} (c : Constraint (insert eqRel Γ) n)
    (hc : c.rel ∉ Γ) : ∃ u v : Fin n, ∀ a, c.Holds a ↔ a u = a v := by
  obtain ⟨rel, mem, scope⟩ := c
  have : rel = eqRel := by
    rcases mem with h | h
    · exact h
    · exact absurd h hc
  subst this
  exact ⟨scope (0 : Fin 2), scope (1 : Fin 2), fun a => Iff.rfl⟩

/-- Equality elimination: identify variables along the equivalence relation
generated by the `eqRel` constraints, rewrite the remaining scopes through a choice of class
representatives, drop the equality constraints. Size does not grow. -/
theorem exists_eqRel_elim {Γ : ConstraintLanguage α} (I : Instance (insert eqRel Γ)) :
    ∃ J : Instance Γ, (J.Satisfiable ↔ I.Satisfiable) ∧ J.size ≤ I.size := by
  classical
  let E : (Fin I.n → α) → Prop := fun a => ∀ c ∈ I.cs, c.rel ∉ Γ → c.Holds a
  let s : Setoid (Fin I.n) := ⟨fun i j => ∀ a, E a → a i = a j,
    ⟨fun _ _ _ => rfl, fun h a ha => (h a ha).symm, fun h1 h2 a ha => (h1 a ha).trans (h2 a ha)⟩⟩
  let rep : Fin I.n → Fin I.n := fun i => (Quotient.mk s i).out
  have hrep : ∀ i, s (rep i) i := fun i => Quotient.mk_out (s := s) i
  let f : Constraint (insert eqRel Γ) I.n → Option (Constraint Γ I.n) := fun c =>
    if h : c.rel ∈ Γ then some ⟨c.rel, h, rep ∘ c.scope⟩ else none
  refine ⟨⟨I.n, I.cs.filterMap f⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨b, hb⟩
    refine ⟨b ∘ rep, fun c hcI => ?_⟩
    by_cases hc : c.rel ∈ Γ
    · exact hb ⟨c.rel, hc, rep ∘ c.scope⟩ (List.mem_filterMap.2 ⟨c, hcI, by simp [f, hc]⟩)
    · obtain ⟨u, v, huv⟩ := eqElim_eq_of_not_mem c hc
      rw [huv]
      have hq : rep u = rep v := by
        change (Quotient.mk s u).out = (Quotient.mk s v).out
        rw [Quotient.sound (s := s) (fun a ha => (huv a).1 (ha c hcI hc))]
      simp only [Function.comp_apply, hq]
  · rintro ⟨a, ha⟩
    have hE : E a := fun c hc _ => ha c hc
    have har : a ∘ rep = a := funext fun i => hrep i a hE
    refine ⟨a, fun d hd => ?_⟩
    obtain ⟨c, hcI, hfc⟩ := List.mem_filterMap.1 hd
    by_cases hc : c.rel ∈ Γ
    · simp only [f, hc, ↓reduceDIte, Option.some.injEq] at hfc
      subst hfc
      change a ∘ (rep ∘ c.scope) ∈ c.rel.2
      rw [← Function.comp_assoc, har]
      exact ha c hcI
    · simp [f, hc] at hfc
  · simp only [Instance.size]
    have := eqElim_sum_filterMap_le I.cs f (fun c => c.rel.1 + 1) (fun c => c.rel.1 + 1)
      (fun c d hcd => by
        simp only [f] at hcd
        split_ifs at hcd with hc
        · simp only [Option.some.injEq] at hcd
          subst hcd
          exact le_rfl)
    omega

end CSP
