/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Combinatorics.CSP.Polymorphism
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Tactic.FinCases

/-!
# Boolean relations closed under the Schaefer operations

We define the six Schaefer operations on `Bool` (the constants, binary `AND` and `OR`, ternary
majority and minority) and characterize the relations they preserve.

## Main definitions

* `CSP.falseOp`, `CSP.trueOp`, `CSP.andOp`, `CSP.orOp`, `CSP.majOp`, `CSP.minOp`.
* `CSP.SchaeferTractable Γ`: one of the six operations is a polymorphism of `Γ`.
* `CSP.Clause`, `CSP.ClauseDefinable`, `CSP.LinEq`, `CSP.AffineDefinable`.

## Main results

* `CSP.preserves_falseOp_iff`, `CSP.preserves_trueOp_iff`: 0-valid and 1-valid relations.
* `CSP.clauseDefinable_isHorn_iff`: Horn relations are exactly the `AND`-closed ones
  (McKinsey 1943).
* `CSP.clauseDefinable_isDualHorn_iff`: dual Horn relations are exactly the `OR`-closed ones.
* `CSP.clauseDefinable_isBijunctive_iff`: 2-CNF relations are exactly the majority-closed ones.
* `CSP.affineDefinable_iff`: affine relations are exactly the minority-closed ones.

## References

* [T. J. Schaefer, *The complexity of satisfiability problems*][Schaefer1978]
* [E. Böhler, N. Creignou, S. Reith, H. Vollmer, *Playing with Boolean blocks, part I: Post's
  lattice with applications to complexity theory*][BoehlerCreignouReithVollmer2003]
* [H. Chen, *A rendezvous of logic, complexity, and algebra*][Chen2009]
-/

@[expose] public section

namespace CSP

/-! ### The six Schaefer operations -/

/-- Unary constant `0`. -/
def falseOp : Operation Bool 1 := fun _ => false
/-- Unary constant `1`. -/
def trueOp : Operation Bool 1 := fun _ => true
/-- Binary AND. -/
def andOp : Operation Bool 2 := fun x => x 0 && x 1
/-- Binary OR. -/
def orOp : Operation Bool 2 := fun x => x 0 || x 1
/-- Ternary majority. -/
def majOp : Operation Bool 3 := fun x => (x 0 && x 1) || (x 1 && x 2) || (x 0 && x 2)
/-- Ternary minority `x ⊕ y ⊕ z`. -/
def minOp : Operation Bool 3 := fun x => xor (x 0) (xor (x 1) (x 2))

/-- Schaefer's tractability condition: one of the six operations is a polymorphism. -/
def SchaeferTractable (Γ : ConstraintLanguage Bool) : Prop :=
  falseOp ∈ polymorphisms Γ 1 ∨ trueOp ∈ polymorphisms Γ 1 ∨ andOp ∈ polymorphisms Γ 2 ∨ orOp ∈
    polymorphisms Γ 2 ∨
    majOp ∈ polymorphisms Γ 3 ∨ minOp ∈ polymorphisms Γ 3

/-! ### Clauses and linear equations -/

/-- A clause `⋁_{i ∈ pos} xᵢ ∨ ⋁_{i ∈ neg} ¬xᵢ` (the empty clause is unsatisfiable). -/
structure Clause (k : ℕ) where
  /-- Variables occurring as positive literals. -/
  pos : Finset (Fin k)
  /-- Variables occurring as negative literals. -/
  neg : Finset (Fin k)

/-- An assignment satisfies a clause. -/
def Clause.Sat {k : ℕ} (c : Clause k) (x : Fin k → Bool) : Prop :=
  (∃ i ∈ c.pos, x i = true) ∨ (∃ i ∈ c.neg, x i = false)

/-- Horn: at most one positive literal. -/
def Clause.IsHorn {k : ℕ} (c : Clause k) : Prop := c.pos.card ≤ 1
/-- Dual Horn: at most one negative literal. -/
def Clause.IsDualHorn {k : ℕ} (c : Clause k) : Prop := c.neg.card ≤ 1
/-- Bijunctive (2-CNF): at most two literals. -/
def Clause.IsBijunctive {k : ℕ} (c : Clause k) : Prop := c.pos.card + c.neg.card ≤ 2

/-- `R` is the solution set of a finite CNF all of whose clauses satisfy `P`. -/
def ClauseDefinable {k : ℕ} (P : Clause k → Prop) (R : Relation Bool k) : Prop :=
  ∃ cs : List (Clause k), (∀ c ∈ cs, P c) ∧ R = {x | ∀ c ∈ cs, c.Sat x}

/-- A linear equation over GF(2): `⊕_{i ∈ support} xᵢ = rhs`. -/
structure LinEq (k : ℕ) where
  /-- The variables occurring in the equation. -/
  support : Finset (Fin k)
  /-- The right-hand side. -/
  rhs : Bool

/-- An assignment satisfies a GF(2)-linear equation. -/
def LinEq.Sat {k : ℕ} (e : LinEq k) (x : Fin k → Bool) : Prop :=
  (e.support.filter (fun i => x i = true)).card % 2 = (if e.rhs then 1 else 0)

/-- `R` is the solution set of a finite system of GF(2)-linear equations. -/
def AffineDefinable {k : ℕ} (R : Relation Bool k) : Prop :=
  ∃ es : List (LinEq k), R = {x | ∀ e ∈ es, e.Sat x}

/-- 0-valid relations. -/
theorem preserves_falseOp_iff {k : ℕ} (R : Relation Bool k) :
    Preserves falseOp R ↔ (R.Nonempty → (fun _ => false) ∈ R) := by
  constructor
  · rintro h ⟨x, hx⟩
    exact h (fun _ => x) (fun _ => hx)
  · intro h t ht
    exact h ⟨t 0, ht 0⟩

/-- 1-valid. -/
theorem preserves_trueOp_iff {k : ℕ} (R : Relation Bool k) :
    Preserves trueOp R ↔ (R.Nonempty → (fun _ => true) ∈ R) := by
  constructor
  · rintro h ⟨x, hx⟩
    exact h (fun _ => x) (fun _ => hx)
  · intro h t ht
    exact h ⟨t 0, ht 0⟩

/-- Horn, easy direction. -/
theorem preserves_andOp_of_horn {k : ℕ} {R : Relation Bool k}
    (h : ClauseDefinable Clause.IsHorn R) : Preserves andOp R := by
  obtain ⟨cs, hH, rfl⟩ := h
  intro t ht c hc
  have h0 : c.Sat (t 0) := ht 0 c hc
  have h1 : c.Sat (t 1) := ht 1 c hc
  rcases h0 with ⟨i, hi, h0i⟩ | ⟨i, hi, h0i⟩
  · rcases h1 with ⟨j, hj, h1j⟩ | ⟨j, hj, h1j⟩
    · have : i = j := Finset.card_le_one.1 (hH c hc) i hi j hj
      subst this
      exact Or.inl ⟨i, hi, by simp [andOp, h0i, h1j]⟩
    · exact Or.inr ⟨j, hj, by simp [andOp, h1j]⟩
  · exact Or.inr ⟨i, hi, by simp [andOp, h0i]⟩

/-! ### Cutting off tuples -/

/-- Generic cut lemma: if every tuple outside `R` is cut off by a constraint of shape `P`
satisfied by all of `R`, then `R` is the solution set of a finite list of such constraints. -/
theorem exists_list_of_cuts {α β : Type*} [Finite α] {k : ℕ} (Sat : β → (Fin k → α) → Prop)
    (P : β → Prop) (R : Relation α k)
    (h : ∀ x, x ∉ R → ∃ c, P c ∧ (∀ y ∈ R, Sat c y) ∧ ¬ Sat c x) :
    ∃ cs : List β, (∀ c ∈ cs, P c) ∧ R = {x | ∀ c ∈ cs, Sat c x} := by
  classical
  have := Fintype.ofFinite α
  choose g hg using fun x : {x // x ∉ R} => h x.val x.property
  refine ⟨(Finset.univ : Finset {x // x ∉ R}).toList.map g, ?_, ?_⟩
  · simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    rintro c ⟨x, rfl⟩
    exact (hg x).1
  · ext y
    simp only [Set.mem_ofPred_eq, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro hy x
      exact (hg x).2.1 y hy
    · intro hy
      by_contra hyR
      exact (hg ⟨y, hyR⟩).2.2 (hy ⟨y, hyR⟩)

theorem and_mem_of_preserves {k : ℕ} {R : Relation Bool k} (h : Preserves andOp R)
    {a b : Fin k → Bool}
    (ha : a ∈ R) (hb : b ∈ R) : (fun i => a i && b i) ∈ R := by
  have := h ![a, b] (by intro j; fin_cases j <;> simpa)
  convert this using 1
  funext i
  rfl

theorem or_mem_of_preserves {k : ℕ} {R : Relation Bool k} (h : Preserves orOp R)
    {a b : Fin k → Bool}
    (ha : a ∈ R) (hb : b ∈ R) : (fun i => a i || b i) ∈ R := by
  have := h ![a, b] (by intro j; fin_cases j <;> simpa)
  convert this using 1
  funext i
  rfl

theorem maj_mem_of_preserves {k : ℕ} {R : Relation Bool k} (h : Preserves majOp R)
    {a b c : Fin k → Bool} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) :
    (fun i => majOp ![a i, b i, c i]) ∈ R := by
  have := h ![a, b, c] (by intro j; fin_cases j <;> simpa)
  convert this using 1
  funext i
  congr 1
  funext j
  fin_cases j <;> rfl

theorem min_mem_of_preserves {k : ℕ} {R : Relation Bool k} (h : Preserves minOp R)
    {a b c : Fin k → Bool} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) :
    (fun i => xor (a i) (xor (b i) (c i))) ∈ R := by
  have := h ![a, b, c] (by intro j; fin_cases j <;> simpa)
  convert this using 1
  funext i
  rfl

theorem majOp_eq_of_two {a b c d : Bool}
    (h : (a = d ∧ b = d) ∨ (a = d ∧ c = d) ∨ (b = d ∧ c = d)) : majOp ![a, b, c] = d := by
  revert h; revert a b c d; decide

/-- Cut for Horn: a tuple outside an `andOp`-closed relation is cut off by a Horn clause. -/
theorem horn_cut {k : ℕ} {R : Relation Bool k} (h : Preserves andOp R) (x : Fin k → Bool)
    (hx : x ∉ R) : ∃ c : Clause k, c.IsHorn ∧ (∀ y ∈ R, c.Sat y) ∧ ¬ c.Sat x := by
  classical
  let U := Finset.univ.filter (fun r : Fin k → Bool => r ∈ R ∧ ∀ i, x i = true → r i = true)
  by_cases hU : U.Nonempty
  · obtain ⟨a, ha⟩ := Finset.exists_minimal hU
    have haU : a ∈ R ∧ ∀ i, x i = true → a i = true := by simpa [U] using ha.1
    have hleast : ∀ r ∈ R, (∀ i, x i = true → r i = true) → ∀ i, a i = true → r i = true := by
      intro r hr hrx
      have hb : (fun i => a i && r i) ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨and_mem_of_preserves h haU.1 hr, fun i hi => ?_⟩
        simp [haU.2 i hi, hrx i hi]
      have hle : (fun i => a i && r i) ≤ a := fun i => by
        change (a i && r i) ≤ a i
        cases a i <;> cases r i <;> decide
      have := ha.2 hb hle
      intro i hai
      have hi := this i
      simp only at hi
      rw [hai] at hi
      revert hi
      cases r i <;> simp
    have hj : ∃ j, a j = true ∧ x j = false := by
      by_contra hno
      push Not at hno
      apply hx
      convert haU.1 using 1
      funext i
      cases hxi : x i
      · cases hai : a i
        · rfl
        · exact absurd hxi (by simp [hno i hai])
      · exact (haU.2 i hxi).symm
    obtain ⟨j, haj, hxj⟩ := hj
    refine ⟨⟨{j}, Finset.univ.filter (fun i => x i = true)⟩, ?_, ?_, ?_⟩
    · simp [Clause.IsHorn]
    · intro y hy
      by_cases hyx : ∀ i, x i = true → y i = true
      · exact Or.inl ⟨j, by simp, hleast y hy hyx j haj⟩
      · push Not at hyx
        obtain ⟨i, hxi, hyi⟩ := hyx
        exact Or.inr ⟨i, by simp [hxi], by simpa using hyi⟩
    · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
      · rw [Finset.mem_singleton] at hi; subst hi; simp_all
      · simp at hi; simp_all
  · refine ⟨⟨∅, Finset.univ.filter (fun i => x i = true)⟩, ?_, ?_, ?_⟩
    · simp [Clause.IsHorn]
    · intro y hy
      by_cases hyx : ∀ i, x i = true → y i = true
      · exact absurd ⟨y, by simpa [U, hy] using hyx⟩ hU
      · push Not at hyx
        obtain ⟨i, hxi, hyi⟩ := hyx
        exact Or.inr ⟨i, by simp [hxi], by simpa using hyi⟩
    · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
      · simp at hi
      · simp at hi; simp_all

/-- Cut for dual Horn: a tuple outside an `orOp`-closed relation is cut off by a dual
Horn clause. -/
theorem dualHorn_cut {k : ℕ} {R : Relation Bool k} (h : Preserves orOp R) (x : Fin k → Bool)
    (hx : x ∉ R) : ∃ c : Clause k, c.IsDualHorn ∧ (∀ y ∈ R, c.Sat y) ∧ ¬ c.Sat x := by
  classical
  let U := Finset.univ.filter (fun r : Fin k → Bool => r ∈ R ∧ ∀ i, x i = false → r i = false)
  by_cases hU : U.Nonempty
  · obtain ⟨a, ha⟩ := Finset.exists_maximal hU
    have haU : a ∈ R ∧ ∀ i, x i = false → a i = false := by simpa [U] using ha.1
    have hgreat : ∀ r ∈ R, (∀ i, x i = false → r i = false) →
        ∀ i, a i = false → r i = false := by
      intro r hr hrx
      have hb : (fun i => a i || r i) ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨or_mem_of_preserves h haU.1 hr, fun i hi => ?_⟩
        simp [haU.2 i hi, hrx i hi]
      have hle : a ≤ (fun i => a i || r i) := fun i => by
        change a i ≤ (a i || r i)
        cases a i <;> cases r i <;> decide
      have := ha.2 hb hle
      intro i hai
      have hi := this i
      simp only at hi
      rw [hai] at hi
      revert hi
      cases r i <;> simp
    have hj : ∃ j, a j = false ∧ x j = true := by
      by_contra hno
      push Not at hno
      apply hx
      convert haU.1 using 1
      funext i
      cases hxi : x i
      · exact (haU.2 i hxi).symm
      · cases hai : a i
        · exact absurd hxi (by simp [hno i hai])
        · rfl
    obtain ⟨j, haj, hxj⟩ := hj
    refine ⟨⟨Finset.univ.filter (fun i => x i = false), {j}⟩, ?_, ?_, ?_⟩
    · simp [Clause.IsDualHorn]
    · intro y hy
      by_cases hyx : ∀ i, x i = false → y i = false
      · exact Or.inr ⟨j, by simp, hgreat y hy hyx j haj⟩
      · push Not at hyx
        obtain ⟨i, hxi, hyi⟩ := hyx
        exact Or.inl ⟨i, by simp [hxi], by simpa using hyi⟩
    · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
      · simp at hi; simp_all
      · rw [Finset.mem_singleton] at hi; subst hi; simp_all
  · refine ⟨⟨Finset.univ.filter (fun i => x i = false), ∅⟩, ?_, ?_, ?_⟩
    · simp [Clause.IsDualHorn]
    · intro y hy
      by_cases hyx : ∀ i, x i = false → y i = false
      · exact absurd ⟨y, by simpa [U, hy] using hyx⟩ hU
      · push Not at hyx
        obtain ⟨i, hxi, hyi⟩ := hyx
        exact Or.inl ⟨i, by simp [hxi], by simpa using hyi⟩
    · rintro (⟨i, hi, hxi⟩ | ⟨i, hi, hxi⟩)
      · simp at hi; simp_all
      · simp at hi

/-- A majority-closed relation containing, for every pair of coordinates, a tuple agreeing
with `x` there, contains a tuple agreeing with `x` on any finite set plus any pair. -/
theorem maj_extend {k : ℕ} {R : Relation Bool k} (h : Preserves majOp R) (x : Fin k → Bool)
    (hpair : ∀ i j, ∃ r ∈ R, r i = x i ∧ r j = x j) (S : Finset (Fin k)) :
    ∀ j l, ∃ r ∈ R, r j = x j ∧ r l = x l ∧ ∀ i ∈ S, r i = x i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro j l
    obtain ⟨r, hr, h1, h2⟩ := hpair j l
    exact ⟨r, hr, h1, h2, by simp⟩
  | insert a S _ ih =>
    intro j l
    obtain ⟨r1, hr1, h1j, h1l, h1S⟩ := ih j l
    obtain ⟨r2, hr2, h2j, h2a, h2S⟩ := ih j a
    obtain ⟨r3, hr3, h3l, h3a, h3S⟩ := ih l a
    refine ⟨_, maj_mem_of_preserves h hr1 hr2 hr3, ?_, ?_, ?_⟩
    · exact majOp_eq_of_two (Or.inl ⟨h1j, h2j⟩)
    · exact majOp_eq_of_two (Or.inr (Or.inl ⟨h1l, h3l⟩))
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact majOp_eq_of_two (Or.inr (Or.inr ⟨h2a, h3a⟩))
      · exact majOp_eq_of_two (Or.inl ⟨h1S i hi, h2S i hi⟩)

/-- Cut for bijunctive: a tuple outside a `majOp`-closed relation is cut off by a clause
with at most two literals. -/
theorem bijunctive_cut {k : ℕ} {R : Relation Bool k} (h : Preserves majOp R) (x : Fin k → Bool)
    (hx : x ∉ R) : ∃ c : Clause k, c.IsBijunctive ∧ (∀ y ∈ R, c.Sat y) ∧ ¬ c.Sat x := by
  classical
  by_cases hR : R.Nonempty
  · have hij : ∃ i j, ∀ r ∈ R, r i ≠ x i ∨ r j ≠ x j := by
      by_contra hno
      push Not at hno
      obtain ⟨r0, hr0⟩ := hR
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        apply hx
        rwa [Subsingleton.elim x r0]
      · obtain ⟨r, hr, -, -, hS⟩ := maj_extend h x hno Finset.univ ⟨0, hk⟩ ⟨0, hk⟩
        apply hx
        convert hr using 1
        funext i
        exact (hS i (Finset.mem_univ i)).symm
    obtain ⟨i, j, hij⟩ := hij
    refine ⟨⟨({i, j} : Finset (Fin k)).filter (fun l => x l = false),
      ({i, j} : Finset (Fin k)).filter (fun l => ¬ x l = false)⟩, ?_, ?_, ?_⟩
    · simp only [Clause.IsBijunctive]
      rw [Finset.card_filter_add_card_filter_not]
      exact Finset.card_le_two
    · intro y hy
      have key : ∃ l ∈ ({i, j} : Finset (Fin k)), y l ≠ x l := by
        rcases hij y hy with h1 | h1
        · exact ⟨i, by simp, h1⟩
        · exact ⟨j, by simp, h1⟩
      obtain ⟨l, hl, hyl⟩ := key
      cases hxl : x l
      · exact Or.inl ⟨l, by simp [hl, hxl], by simpa [hxl] using hyl⟩
      · exact Or.inr ⟨l, by simp [hl, hxl], by simpa [hxl] using hyl⟩
    · rintro (⟨l, hl, hxl⟩ | ⟨l, hl, hxl⟩)
      · simp only [Finset.mem_filter] at hl; simp_all
      · simp only [Finset.mem_filter] at hl; simp_all
  · refine ⟨⟨∅, ∅⟩, by simp [Clause.IsBijunctive], fun y hy => absurd ⟨y, hy⟩ hR, ?_⟩
    rintro (⟨l, hl, -⟩ | ⟨l, hl, -⟩) <;> simp at hl

/-- Boolean vectors as vectors over `ZMod 2`. -/
def toZMod {k : ℕ} (y : Fin k → Bool) : Fin k → ZMod 2 := fun i => if y i then 1 else 0

theorem linEq_sat_iff {k : ℕ} (e : LinEq k) (y : Fin k → Bool) :
    e.Sat y ↔ (∑ i ∈ e.support, toZMod y i) = (if e.rhs then 1 else 0) := by
  have hsum : (∑ i ∈ e.support, toZMod y i) =
      ((e.support.filter (fun i => y i = true)).card : ZMod 2) := by
    simp [toZMod]
  have key : ∀ n b : ℕ, b < 2 → (n % 2 = b ↔ (n : ZMod 2) = b) := by
    intro n b hb
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hb]
  rw [hsum, LinEq.Sat]
  cases e.rhs
  · simpa using key _ 0 (by norm_num)
  · simpa using key _ 1 (by norm_num)

private theorem zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- Cut for affine: a tuple outside a `minOp`-closed relation is cut off by a
GF(2)-linear equation. -/
theorem affine_cut {k : ℕ} {R : Relation Bool k} (h : Preserves minOp R) (x : Fin k → Bool)
    (hx : x ∉ R) : ∃ e : LinEq k, (∀ y ∈ R, e.Sat y) ∧ ¬ e.Sat x := by
  classical
  by_cases hR : R.Nonempty
  · obtain ⟨r0, hr0⟩ := hR
    let d : (Fin k → Bool) → (Fin k → ZMod 2) := fun y => toZMod (fun i => xor (y i) (r0 i))
    let V : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) (d '' R)
    have hV : ∀ v ∈ V, ∃ r ∈ R, v = d r := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨r, hr, rfl⟩ := hv
        exact ⟨r, hr, rfl⟩
      | zero =>
        refine ⟨r0, hr0, ?_⟩
        funext i
        simp [d, toZMod]
      | add v w _ _ hv hw =>
        obtain ⟨r1, hr1, rfl⟩ := hv
        obtain ⟨r2, hr2, rfl⟩ := hw
        refine ⟨_, min_mem_of_preserves h hr1 hr2 hr0, ?_⟩
        funext i
        have key : ∀ p q t : Bool, ((if xor p t then 1 else 0 : ZMod 2) +
            (if xor q t then 1 else 0)) = if xor (xor p (xor q t)) t then 1 else 0 := by decide
        exact key _ _ _
      | smul c v _ hv =>
        obtain ⟨r, hr, rfl⟩ := hv
        rcases zmod2_cases c with rfl | rfl
        · refine ⟨r0, hr0, ?_⟩
          rw [zero_smul]
          funext i
          simp [d, toZMod]
        · exact ⟨r, hr, one_smul _ _⟩
    have hxV : d x ∉ V := by
      intro hxv
      obtain ⟨r, hr, hrx⟩ := hV _ hxv
      apply hx
      convert hr using 1
      funext i
      have := congrFun hrx i
      have key : ∀ p q t : Bool, ((if xor p t then 1 else 0 : ZMod 2) =
          if xor q t then 1 else 0) → q = p := by decide
      exact (key (x i) (r i) (r0 i) this).symm
    obtain ⟨f, hfx, hfV⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxV inferInstance
    have hf0 : ∀ y ∈ R, f (d y) = 0 := by
      intro y hy
      have : f (d y) ∈ V.map f := Submodule.mem_map_of_mem (Submodule.subset_span ⟨y, hy, rfl⟩)
      rw [hfV] at this
      exact (Submodule.mem_bot (ZMod 2)).1 this
    have hsplit : ∀ y, f (toZMod y) = f (d y) + f (toZMod r0) := by
      intro y
      rw [← map_add]
      congr 1
      funext i
      have key : ∀ p t : Bool, (if p then 1 else 0 : ZMod 2) =
          (if xor p t then 1 else 0) + (if t then 1 else 0) := by decide
      exact key _ _
    let w : Fin k → ZMod 2 := fun i => f (fun j => if i = j then 1 else 0)
    have hfsum : ∀ y, f (toZMod y) = ∑ i ∈ Finset.univ.filter (fun i => w i = 1), toZMod y i := by
      intro y
      rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      change toZMod y i • w i = _
      rcases zmod2_cases (w i) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    have h01 : ∀ c : ZMod 2, c = (if decide (c = 1) then 1 else 0) := by
      intro c; rcases zmod2_cases c with rfl | rfl <;> decide
    refine ⟨⟨Finset.univ.filter (fun i => w i = 1), decide (f (toZMod r0) = 1)⟩, ?_, ?_⟩
    · intro y hy
      rw [linEq_sat_iff]
      simp only
      rw [← hfsum, hsplit, hf0 y hy, zero_add]
      exact h01 _
    · rw [linEq_sat_iff]
      simp only
      rw [← hfsum, hsplit, ← h01]
      intro hc
      exact hfx (by simpa using hc)
  · refine ⟨⟨∅, true⟩, fun y hy => absurd ⟨y, hy⟩ hR, ?_⟩
    simp [LinEq.Sat]

/-- Horn, hard direction: an AND-closed relation is Horn-definable (McKinsey 1943;
standard proof: `R` is the set of models of all Horn clauses true in `R`; a tuple `x ∉ R`
is cut off using the AND of the tuples of `R` above `x`). -/
theorem horn_of_preserves_andOp {k : ℕ} {R : Relation Bool k} (h : Preserves andOp R) :
    ClauseDefinable Clause.IsHorn R := by
  exact exists_list_of_cuts (fun c x => Clause.Sat c x) _ R (horn_cut h)

/-- A Boolean relation is Horn-definable iff it is preserved by `andOp`. -/
theorem clauseDefinable_isHorn_iff {k : ℕ} {R : Relation Bool k} :
    ClauseDefinable Clause.IsHorn R ↔ Preserves andOp R :=
  ⟨preserves_andOp_of_horn, horn_of_preserves_andOp⟩

/-- Dual Horn, easy direction. -/
theorem preserves_orOp_of_dualHorn {k : ℕ} {R : Relation Bool k}
    (h : ClauseDefinable Clause.IsDualHorn R) : Preserves orOp R := by
  obtain ⟨cs, hH, rfl⟩ := h
  intro t ht c hc
  have h0 : c.Sat (t 0) := ht 0 c hc
  have h1 : c.Sat (t 1) := ht 1 c hc
  rcases h0 with ⟨i, hi, h0i⟩ | ⟨i, hi, h0i⟩
  · exact Or.inl ⟨i, hi, by simp [orOp, h0i]⟩
  · rcases h1 with ⟨j, hj, h1j⟩ | ⟨j, hj, h1j⟩
    · exact Or.inl ⟨j, hj, by simp [orOp, h1j]⟩
    · have : i = j := Finset.card_le_one.1 (hH c hc) i hi j hj
      subst this
      exact Or.inr ⟨i, hi, by simp [orOp, h0i, h1j]⟩

/-- Dual Horn, hard direction (dual of `horn_of_preserves_andOp`). -/
theorem dualHorn_of_preserves_orOp {k : ℕ} {R : Relation Bool k} (h : Preserves orOp R) :
    ClauseDefinable Clause.IsDualHorn R := by
  exact exists_list_of_cuts (fun c x => Clause.Sat c x) _ R (dualHorn_cut h)

/-- A Boolean relation is dual-Horn-definable iff it is preserved by `orOp`. -/
theorem clauseDefinable_isDualHorn_iff {k : ℕ} {R : Relation Bool k} :
    ClauseDefinable Clause.IsDualHorn R ↔ Preserves orOp R :=
  ⟨preserves_orOp_of_dualHorn, dualHorn_of_preserves_orOp⟩

/-- Bijunctive, easy direction: 2-CNF solution sets are majority-closed (each of three
tuples satisfies one of the ≤ 2 literals; two of them share a literal, and the majority
then satisfies it). -/
theorem preserves_majOp_of_bijunctive {k : ℕ} {R : Relation Bool k}
    (h : ClauseDefinable Clause.IsBijunctive R) : Preserves majOp R := by
  classical
  obtain ⟨cs, hB, rfl⟩ := h
  intro t ht c hc
  by_contra hns
  have hnp : ∀ i ∈ c.pos, majOp (fun j => t j i) ≠ true := fun i hi h' =>
    hns (Or.inl ⟨i, hi, h'⟩)
  have hnn : ∀ i ∈ c.neg, majOp (fun j => t j i) ≠ false := fun i hi h' =>
    hns (Or.inr ⟨i, hi, h'⟩)
  let L : Finset (Fin k × Bool) :=
    c.pos.image (fun i => (i, true)) ∪ c.neg.image (fun i => (i, false))
  have hL : ∀ l ∈ L, ∀ j k : Fin 3, j ≠ k → t j l.1 = l.2 → t k l.1 = l.2 → False := by
    rintro ⟨i, s⟩ hl j k hjk hj hk
    simp only [L, Finset.mem_union, Finset.mem_image, Prod.mk.injEq] at hl
    rcases hl with ⟨i', hi, rfl, rfl⟩ | ⟨i', hi, rfl, rfl⟩
    · have := hnp i' hi
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp [majOp, hj, hk] at this
    · have := hnn i' hi
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp [majOp, hj, hk] at this
  have hw : ∀ j, ∃ l ∈ L, t j l.1 = l.2 := by
    intro j
    rcases ht j c hc with ⟨i, hi, hji⟩ | ⟨i, hi, hji⟩
    · exact ⟨(i, true), Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi), hji⟩
    · exact ⟨(i, false), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), hji⟩
  obtain ⟨l0, h0, e0⟩ := hw 0
  obtain ⟨l1, h1, e1⟩ := hw 1
  obtain ⟨l2, h2, e2⟩ := hw 2
  have h3 : 2 < L.card := by
    refine Finset.two_lt_card.2 ⟨l0, h0, l1, h1, l2, h2, ?_, ?_, ?_⟩
    · rintro rfl
      exact hL _ h0 0 1 (by decide) e0 e1
    · rintro rfl
      exact hL _ h0 0 2 (by decide) e0 e2
    · rintro rfl
      exact hL _ h1 1 2 (by decide) e1 e2
  have hc2 : L.card ≤ c.pos.card + c.neg.card :=
    (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  have := hB c hc
  simp only [Clause.IsBijunctive] at this
  omega

/-- Bijunctive, hard direction (Schaefer 1978): a majority-closed relation is the set of
models of its 2-clause consequences (a majority-closed relation is determined by its
binary projections). -/
theorem bijunctive_of_preserves_majOp {k : ℕ} {R : Relation Bool k} (h : Preserves majOp R) :
    ClauseDefinable Clause.IsBijunctive R := by
  exact exists_list_of_cuts (fun c x => Clause.Sat c x) _ R (bijunctive_cut h)

/-- A Boolean relation is 2-CNF-definable iff it is preserved by `majOp`. -/
theorem clauseDefinable_isBijunctive_iff {k : ℕ} {R : Relation Bool k} :
    ClauseDefinable Clause.IsBijunctive R ↔ Preserves majOp R :=
  ⟨preserves_majOp_of_bijunctive, bijunctive_of_preserves_majOp⟩

/-- Affine, easy direction: solution sets of GF(2)-linear systems are closed under
`x ⊕ y ⊕ z`. -/
theorem preserves_minOp_of_affine {k : ℕ} {R : Relation Bool k} (h : AffineDefinable R) :
    Preserves minOp R := by
  obtain ⟨es, rfl⟩ := h
  intro t ht e he
  have h0 := (linEq_sat_iff e _).1 (ht 0 e he)
  have h1 := (linEq_sat_iff e _).1 (ht 1 e he)
  have h2 := (linEq_sat_iff e _).1 (ht 2 e he)
  rw [linEq_sat_iff]
  have hs : ∑ i ∈ e.support, toZMod (fun i => minOp (fun j => t j i)) i =
      ∑ i ∈ e.support, toZMod (t 0) i + ∑ i ∈ e.support, toZMod (t 1) i +
      ∑ i ∈ e.support, toZMod (t 2) i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hx : ∀ a b c : Bool, (if xor a (xor b c) = true then 1 else 0 : ZMod 2) =
        (if a = true then 1 else 0) + (if b = true then 1 else 0) +
          (if c = true then 1 else 0) := by decide
    exact hx (t 0 i) (t 1 i) (t 2 i)
  rw [hs, h0, h1, h2]
  cases e.rhs <;> decide

/-- Affine, hard direction: a minority-closed relation is empty or a coset of a
GF(2)-subspace, hence the solution set of a linear system. -/
theorem affine_of_preserves_minOp {k : ℕ} {R : Relation Bool k} (h : Preserves minOp R) :
    AffineDefinable R := by
  obtain ⟨es, -, hes⟩ := exists_list_of_cuts (fun e x => LinEq.Sat e x) (fun _ => True) R
    fun x hx => (affine_cut h x hx).imp fun _ he => ⟨trivial, he⟩
  exact ⟨es, hes⟩

/-- A Boolean relation is affine iff it is preserved by `minOp`. -/
theorem affineDefinable_iff {k : ℕ} {R : Relation Bool k} : AffineDefinable R ↔ Preserves minOp R :=
  ⟨preserves_minOp_of_affine, affine_of_preserves_minOp⟩

/-- 0-valid languages: an instance is satisfiable iff the all-`false` assignment
satisfies it. (Tractability of the other five classes needs algorithms; not stated here.) -/
theorem satisfiable_iff_of_falseOp {Γ : ConstraintLanguage Bool} (h : falseOp ∈ polymorphisms Γ 1)
    (I : Instance Γ) :
    I.Satisfiable ↔ I.Satisfies (fun _ => false) := by
  constructor
  · rintro ⟨a, ha⟩ c hc
    exact h c.rel c.mem (fun _ => a ∘ c.scope) (fun _ => ha c hc)
  · intro h'
    exact ⟨_, h'⟩

end CSP
