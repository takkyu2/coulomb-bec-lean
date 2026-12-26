module

public import CoulombBEC.TubeCeiling

/-!
# Lower bound for the tilted mass from its unweighted first moment
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ B A M : ℝ} {j : PathGrid b τ}
  {F : j.Background} {y : j.Vertex}

def billPrice (B τ : ℝ) := walkGain * pinFactor B τ
def tubePrice (B τ A : ℝ) := 2 * (billPrice B τ * A) + 1

theorem billPrice_pos (B τ : ℝ) : 0 < billPrice B τ := mul_pos walkGain_pos (pinFactor_pos B τ)

theorem tubePrice_pos (B τ : ℝ) (ha : 0 ≤ A) : 0 < tubePrice B τ A :=
  add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two (mul_nonneg (billPrice_pos ..).le ha))
    zero_lt_one

namespace PathGrid

theorem Fine.bill_estimate (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hb : 0 < B) (hy : siteRadius b.side (meshSite y) ≤ B/128)
    (hf : j.Budget B F A) :
    (𝔼 x, j.tubeBase B y x * j.fieldBill F x) ≤ billPrice B τ * A * j.walk y := by
  obtain ⟨w,hw,hg,_,ha⟩ := hf
  have hs := j.step_pos hτ
  let G := fun i ↦ j.trimPotential B (F i)
  have h₁ (x : j.Track) (i : Fin j.n) : j.tubeBase B y x * (j.s * F i (j.tagPosition x i)) ≤
      j.pin y x * (j.s * G i (j.tagPosition x i)) := by
    have hp : 0 ≤ j.pin y x := pinnedWeight_nn b.side_pos hs _ _
    rw [tubeBase]
    by_cases hx : j.activeTrack B x
    · have hr : siteRadius b.side (meshSite (j.tagPosition x i)) ≤ B/8 :=
        inTube.stay hx hb b.side_pos _
      rw [flag_yes hx,mul_one]
      unfold G trimPotential
      rw [ite_eq_left hr]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hs.le) hp
    rw [flag_no hx,mul_zero,zero_mul]
    exact mul_nonneg hp (mul_nonneg hs.le (j.trim_nn ..))
  have h₂ (i : Fin j.n) :
      (𝔼 x, j.tubeBase B y x * (j.s * F i (j.tagPosition x i))) ≤
        timeSlice j.s i * w i * (billPrice B τ * j.walk y) := by
    refine (expect_le_expect fun x _ ↦ h₁ x i).trans ?_
    have hu := h.1.pin_first hl hs (by push_cast; exact j.duration) hτ ht hy
      (j.trim_nn B (F i)) (hw i) (hg i) i
    refine hu.trans_eq ?_
    unfold walk billPrice
    ring
  simp only [fieldBill,mul_sum,CoulombBEC.avg_sum]
  refine (sum_le_sum (fun i _ ↦ h₂ i)).trans ?_
  rw [← sum_mul,mul_comm (billPrice B τ) A,mul_assoc]
  exact mul_le_mul_of_nonneg_right ha (mul_pos (billPrice_pos ..) (h.walk_pos hτ _)).le

theorem Fine.partition_low (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B)
    (hy : siteRadius b.side (meshSite y) ≤ B/128) (hf : j.Budget B F A) :
    exp (-tubePrice B τ A) * j.walk y ≤ j.tubePartition B y F :=
  exp_half_lower (j.tubeBase_nn hτ B y)
    (mul_nonneg (billPrice_pos ..).le (hf.nonneg hτ)) (h.half hl hτ ht hu hb hy)
      (h.bill_estimate hl hτ ht (zero_lt_one.trans_le hb) hy hf)

end PathGrid

end CoulombBEC
