/-
Copyright (c) 2026 Attia Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Attia Ahmed
-/
module

public import Mathlib.Combinatorics.CSP.Boolean.Post
public import Mathlib.Combinatorics.CSP.Reduction

/-!
# Schaefer's dichotomy theorem for Boolean CSPs

Let `Γ` be a set of Boolean relations. Then exactly one of the following holds:

* `Γ` is preserved by one of the constant `false`, the constant `true`, binary `AND` (Horn),
  binary `OR` (dual Horn), ternary majority (bijunctive), ternary minority (affine);
* the not-all-equal relation `NAE₃ = Bool³ \ {000, 111}` is pp-definable from `Γ`
  (no constants needed).

In the second case `CSP(NAE₃)` reduces to `CSP(Γ)` by an instance translation with a linear
size bound. Together with the NP-hardness of NAE-3-SAT and polynomial-time algorithms for the
six tractable classes (neither is formalized here, as Mathlib has no complexity classes), this
is Schaefer's theorem.

## Main definitions

* `CSP.nae3`: the ternary not-all-equal relation.

## Main results

* `CSP.schaefer_dichotomy`: the dichotomy above.
* `CSP.nae3_ppDefinable_of_not_tractable`: the hardness side, algebraic form.
* `CSP.nae3_reduces_of_not_tractable`: the hardness side as a reduction of instances.

## Implementation notes

`1-in-3` is not closed under negation, so the clean constant-free statement uses `NAE₃`.

## References

* [T. J. Schaefer, *The complexity of satisfiability problems*][Schaefer1978]
* [E. Böhler, N. Creignou, S. Reith, H. Vollmer, *Playing with Boolean blocks, part I: Post's
  lattice with applications to complexity theory*][BoehlerCreignouReithVollmer2003]
* [H. Chen, *A rendezvous of logic, complexity, and algebra*][Chen2009]
* [P. Jeavons, *On the algebraic structure of combinatorial problems*][Jeavons1998]
-/

@[expose] public section

namespace CSP

/-- Not-all-equal, ternary. -/
def nae3 : Relation Bool 3 := {x | ¬ (x 0 = x 1 ∧ x 1 = x 2)}

/-- Projections and negated projections preserve NAE₃. -/
theorem preserves_nae3_of_isEssentiallyUnary {m : ℕ} {f : Operation Bool m}
    (h : IsEssentiallyUnary f) :
    Preserves f nae3 := by
  obtain ⟨i, h | h⟩ := h
  · intro t ht
    simp only [h]
    exact ht i
  · intro t ht
    have hi : ¬ (t i 0 = t i 1 ∧ t i 1 = t i 2) := ht i
    simp only [nae3, Set.mem_ofPred_eq, h]
    simpa using hi

/-- Hardness side of Schaefer's theorem, algebraic form: if none of
the six operations is a polymorphism of `Γ`, then NAE₃ is pp-definable from `Γ`. -/
theorem nae3_ppDefinable_of_not_tractable {Γ : ConstraintLanguage Bool}
    (h : ¬ SchaeferTractable Γ) :
    PPDefinable Γ nae3 :=
  ppDefinable_of_mem_invariants_polymorphisms fun _ _ hf =>
    preserves_nae3_of_isEssentiallyUnary (isEssentiallyUnary_of_not_tractable h hf)

/-- None of the six operations preserves NAE₃. -/
theorem not_preserves_nae3 :
    ¬ Preserves falseOp nae3 ∧ ¬ Preserves trueOp nae3 ∧ ¬ Preserves andOp nae3 ∧
      ¬ Preserves orOp nae3 ∧ ¬ Preserves majOp nae3 ∧ ¬ Preserves minOp nae3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h (fun _ => ![true, false, false]) (fun _ => by simp [nae3])
    simp [nae3, falseOp] at this
  · intro h
    have := h (fun _ => ![true, false, false]) (fun _ => by simp [nae3])
    simp [nae3, trueOp] at this
  · intro h
    have := h ![![true, false, false], ![false, true, false]]
      (fun j => by fin_cases j <;> simp [nae3])
    simp [nae3, andOp] at this
  · intro h
    have := h ![![false, true, true], ![true, false, true]]
      (fun j => by fin_cases j <;> simp [nae3])
    simp [nae3, orOp] at this
  · intro h
    have := h ![![true, false, false], ![false, true, false], ![false, false, true]]
      (fun j => by fin_cases j <;> simp [nae3])
    simp [nae3, majOp] at this
  · intro h
    have := h ![![true, false, false], ![false, true, false], ![false, false, true]]
      (fun j => by fin_cases j <;> simp [nae3])
    simp [nae3, minOp] at this

/-- **Schaefer's dichotomy**, algebraic form: for every Boolean constraint language `Γ`,
exactly one of "`Γ` is Schaefer-tractable" and "NAE₃ is pp-definable from `Γ`" holds. -/
theorem schaefer_dichotomy (Γ : ConstraintLanguage Bool) :
    (SchaeferTractable Γ ∨ PPDefinable Γ nae3) ∧
      ¬ (SchaeferTractable Γ ∧ PPDefinable Γ nae3) := by
  refine ⟨?_, ?_⟩
  · by_cases h : SchaeferTractable Γ
    · exact Or.inl h
    · exact Or.inr (nae3_ppDefinable_of_not_tractable h)
  · rintro ⟨ht, hp⟩
    obtain ⟨n0, n1, na, no, nm, nx⟩ := not_preserves_nae3
    rcases ht with h' | h' | h' | h' | h' | h'
    · exact n0 (preserves_of_ppDefinable hp h')
    · exact n1 (preserves_of_ppDefinable hp h')
    · exact na (preserves_of_ppDefinable hp h')
    · exact no (preserves_of_ppDefinable hp h')
    · exact nm (preserves_of_ppDefinable hp h')
    · exact nx (preserves_of_ppDefinable hp h')

/-- Non-vacuity: `{NAE₃}` itself is on the hard side. -/
example : ¬ SchaeferTractable ({⟨3, nae3⟩} : ConstraintLanguage Bool) := fun h =>
  (schaefer_dichotomy _).2 ⟨h, ppDefinable_of_mem rfl⟩

/-- Hardness reduction: if `Γ` is not Schaefer-tractable,
CSP(NAE₃) translates to CSP(Γ) with the same satisfiability and linear size bound. -/
theorem nae3_reduces_of_not_tractable {Γ : ConstraintLanguage Bool} (h : ¬ SchaeferTractable Γ) :
    ∃ C : ℕ, ∃ T : Instance ({⟨3, nae3⟩} : ConstraintLanguage Bool) → Instance Γ, ∀ I,
      ((T I).Satisfiable ↔ I.Satisfiable) ∧ (T I).size ≤ C * I.size := by
  obtain ⟨C, T, hT⟩ := gadget_reduction (Γ := Γ) (Δ := {⟨3, nae3⟩}) (Set.finite_singleton _)
    (by rintro R rfl; exact nae3_ppDefinable_of_not_tractable h)
  choose J hJ using fun I => exists_eqRel_elim (T I)
  exact ⟨C, J, fun I => ⟨(hJ I).1.trans (hT I).1, (hJ I).2.trans (hT I).2⟩⟩

end CSP
