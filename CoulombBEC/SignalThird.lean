module

public import CoulombBEC.BroadSignal

/-!
# A local third-difference estimate using only the nearest-image metric
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ℓ T : ℝ} {u v : Space}

def thirdStep (F : Space → ℝ) (x y : Space) :=
  F (x+y+y) - 3 * F (x+y) + 3 * F x - F (x-y)

def signalCost (T : ℝ) := T^3 * cloudConstant 3 * (16*(3*T))^4

theorem signalCost_nn (ht : 1 ≤ T) : 0 ≤ signalCost T := by
  have := zero_lt_one.trans_le ht
  have := cloudConstant_pos 3
  unfold signalCost; positivity

@[simp] theorem shiftBy_zero (ℓ : ℝ) : shiftBy ℓ 0 = 0 := by
  ext; simp [shiftBy]

theorem shiftBy_add (ℓ : ℝ) (x y : Space) :
    shiftBy ℓ (x+y) = shiftBy ℓ x + shiftBy ℓ y := by
  ext; simp [shiftBy,add_div]

theorem shiftBy_sub (ℓ : ℝ) (x y : Space) :
    shiftBy ℓ (x-y) = shiftBy ℓ x - shiftBy ℓ y := by
  ext; simp [shiftBy,sub_div]

theorem radius_shiftBy (hl : 0 < ℓ) {x : Space} (hx : ‖x‖ < ℓ/2) :
    siteRadius ℓ (shiftBy ℓ x) = ‖x‖ := by
  rw [← lift_norm hl,shift_lift_small hl hx]

theorem third_cloud {U : Site → ℝ} {R : ℝ} (h : CloudBand ℓ R 0 1 U)
    (hl : 0 < ℓ) (hr : 0 < R) (x : Site) (u v : Space) (hv : ‖v‖ < ℓ/2) :
    |thirdStep (fun w ↦ U (x + shiftBy ℓ w)) u v| ≤ ‖v‖^3 * (cloudConstant 3 / R^4) := by
  let z := shiftBy ℓ v
  let y := x + shiftBy ℓ u
  have he := (((h.diff hl z).diff hl z).diff hl z).bound hl hr (y-z)
  have hh : thirdStep (fun w ↦ U (x + shiftBy ℓ w)) u v =
      spaceStep z (spaceStep z (spaceStep z U)) (y-z) := by
    rw [thirdStep,shiftBy_add,shiftBy_add,shiftBy_sub,← add_assoc,← add_assoc]
    rw [← add_sub_assoc]
    simp only [spaceStep,sub_add_cancel,y,z]
    ring
  rw [hh]
  exact he.trans_eq (by unfold z; rw [radius_shiftBy hl hv]; ring)

theorem signal_third (ht : 1 ≤ T) (hl : 3*T < b.side/2) (x : Site)
    (hu : ‖u‖ ≤ T) (hv : ‖v‖ ≤ T) :
    |thirdStep (fun w ↦ fineSignal b.side (x + shiftBy b.side w)) u v| ≤
      signalCost T * halfTail 3 (siteRadius b.side x) := by
  obtain ⟨R,c,U,hr,hR,h,he⟩ := broad_local (b:=b) (by linarith)
    (show 1 ≤ 3*T by linarith) x
  have ha (w : Space) (hw : ‖w‖ ≤ 3*T) :
      U (x+shiftBy b.side w) = fineSignal b.side (x+shiftBy b.side w) + c := by
    apply he
    rw [add_sub_cancel_left,radius_shiftBy b.side_pos (hw.trans_lt hl)]
    exact hw
  have h₁ : ‖u+v‖ ≤ T+T := (norm_add_le ..).trans (add_le_add hu hv)
  have h₂ : ‖u+v+v‖ ≤ 3*T := (norm_add_le ..).trans (by linarith)
  have h₃ : ‖u-v‖ ≤ 3*T := (norm_sub_le ..).trans (by linarith)
  have he' : thirdStep (fun w ↦ fineSignal b.side (x + shiftBy b.side w)) u v =
      thirdStep (fun w ↦ U (x + shiftBy b.side w)) u v := by
    rw [thirdStep,thirdStep,ha _ h₂,ha _ (by linarith only [h₁,ht]),
      ha _ (by linarith only [hu,ht]),ha _ h₃]
    ring
  rw [he']
  refine (third_cloud h b.side_pos hr x u v (by linarith)).trans ?_
  have hp := zero_lt_one.trans_le ht
  have hn := radius_nn b.side_pos x
  have hc := cloudConstant_pos 3
  have h₄ : (1+siteRadius b.side x)^3 * Real.sqrt (1+siteRadius b.side x) ≤
      (16*(3*T)*R)^4 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hR 4)
    rw [pow_succ _ 3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith only [hn,sq_nonneg (siteRadius b.side x),
      Real.sq_sqrt (show 0 ≤ 1+siteRadius b.side x by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv 3)
    (show 0 ≤ cloudConstant 3/R^4 by positivity)).trans ?_
  rw [signalCost,halfTail,← mul_div_assoc,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₄ (show 0 ≤ T^3 * cloudConstant 3 by positivity)).trans_eq
    (by ring)

end CoulombBEC
