module

public import CoulombBEC.DyadicPrice
public import CoulombBEC.OneLabelTest

/-!
# One displacement test per selected particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {D T N : ℕ} {L ℓ : ℝ}

abbrev TripWitness (D : ℕ) := ClockBlock D × DirectionTest × DirectionTest

def tripTest (ℓ : ℝ) (h : T = 2^D) (L : ℝ) (w : TripWitness D) (t : Fin T) (x : Site) :=
  2 * circleRead ℓ w.2.1 x + tripFactor h L w.1 t * circleRead ℓ w.2.2 x

theorem tripTest_label (hl : 0 < ℓ) (h : T = 2^D) (i : Fin N)
    (w : TripWitness D) (t : Fin T) :
    LabelTest ℓ i (fun X ↦ tripTest ℓ h L w t (site X i)) (tripCharge h L w.1 t) :=
  (LabelTest.direction hl i w.2.1 2).add
    (LabelTest.direction hl i w.2.2 (tripFactor h L w.1 t)) hl

theorem tripTest_value (h : T = 2^D) (w : TripWitness D) (x : Fin (T+1) → Site) :
    pathDiff (tripTest ℓ h L w) x =
      2 * (circleRead ℓ w.2.1 (x (Fin.last T)) - circleRead ℓ w.2.1 (x 0)) +
      tripSlope L w.1.level * (circleRead ℓ w.2.2 (x (w.1.time h).r) -
        circleRead ℓ w.2.2 (x (w.1.time h).l)) := by
  rw [← TimeRange.full_sum (fun i ↦ circleRead ℓ w.2.1 (x i)),
    ← (w.1.time h).telescope (fun i ↦ circleRead ℓ w.2.2 (x i)),mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold tripTest tripFactor
  split <;> ring

theorem tripTest_detect (hl : 0 < ℓ) (hL : 0 < L) {h : T = 2^D} {x : Fin (T+1) → Site}
    (hx : ¬ShortTrip ℓ h x) :
    ∃ w : TripWitness D, 2 * siteRadius ℓ (x (Fin.last T) - x 0) + L*(w.1.level + 1)
      ≤ pathDiff (tripTest ℓ h L w) x := by
  unfold ShortTrip at hx
  obtain ⟨e,he⟩ := not_forall.mp hx
  obtain ⟨d,hd⟩ := direction_cover hl (x (Fin.last T)) (x 0)
  obtain ⟨a,ha⟩ := direction_cover hl (x (e.time h).r) (x (e.time h).l)
  refine ⟨(e,d,a),?_⟩
  rw [tripTest_value]
  exact add_le_add (mul_le_mul_of_nonneg_left hd zero_le_two) ((tripSlope_fine hL e.level).trans
    (mul_le_mul_of_nonneg_left ((le_of_not_ge he).trans ha) (tripSlope_pos hL e.level).le))

end CoulombBEC
