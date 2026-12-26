module

public import CoulombBEC.PlacementStep

/-!
# Simultaneous variational inequalities for arbitrary choices of the moved particles
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}
variable {ι : Type} {L : ι → Site → ℂ} {U : Site → ℝ} {c : ℝ}
variable {b : Box}

def relocationFee (c : ℝ) (a : Option ι) := a.elim 0 (fun _ ↦ c)

theorem TestFloor.placed (h : TestFloor b.side E (pairPotential b U))
    (hL : ∀ r, SiteTrial b.side c (L r)) (hu : Integrable U volume)
    (he : ∀ z, U (-z) = U z) (a : Fin b.N → Option ι) :
    TestFloor b.side (E - ∑ i, relocationFee c (a i)) (menuEnergy b L U a) := by
  let pick (s : Finset (Fin b.N)) (i : Fin b.N) : Option ι := if i ∈ s then a i else none
  suffices hs : ∀ s, TestFloor b.side (E - ∑ i ∈ s, relocationFee c (a i))
      (menuEnergy b L U (pick s)) by
    simpa only [pick,mem_univ,ite_true] using hs univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sub_zero]
    have h0 : pick ∅ = fun _ ↦ none := by funext i; simp [pick]
    rw [h0]
    exact h
  | @insert i s hi ih =>
    rw [sum_insert hi,add_comm,← sub_sub]
    cases ha : a i with
    | none =>
      have h0 : pick (insert i s) = pick s := by
        funext j
        by_cases hj : j = i <;> simp [pick,hj,ha]
      rw [h0,show relocationFee c (none : Option ι) = 0 from rfl,sub_zero]
      exact ih
    | some r =>
      have hx : pick (insert i s) = Function.update (pick s) i (some r) := by
        funext j
        by_cases hj : j = i <;> simp [pick,hj,ha]
      have ht : pick s i = none := ite_eq_right hi
      rw [hx,← place_energy hL hu he ht r]
      exact ih.replace b.side_pos (hL r) i

end CoulombBEC
