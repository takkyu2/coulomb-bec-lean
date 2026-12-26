module

public import CoulombBEC.LocalBridge

/-!
# Uniform upper bound from the negative part of the external potential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {n : ℕ} {s : ℝ} {b : Box} {τ M A B : ℝ}

theorem timeSlice_step (hs : 0 < s) (ht : ((n+1:ℕ):ℝ)*s ≤ 1) (i : Fin n) :
    s ≤ timeSlice s i := by
  have hp : 0 < ((i.val+1:ℕ):ℝ)*s := by positivity
  have hh : ((i.val+1:ℕ):ℝ)*s ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega : i.val+1 ≤ n+1)) hs.le).trans ht
  have hu : sliceRoot (((i.val+1:ℕ):ℝ)*s) ≤ 1 := by
    simpa only [sliceRoot,sqrt_one] using slice_mono hh
  refine le_trans ?_ (le_add_of_nonneg_right (bridgeSlice_nn hs (i.rev.val+1)))
  rw [bridgeSlice,le_div_iff₀ (pow_pos (sliceRoot_pos hp) _)]
  exact mul_le_of_le_one_right hs.le (pow_le_one₀ (sliceRoot_pos hp).le hu)

namespace PathGrid

variable {j : PathGrid b τ} {F : j.Background} {y : j.Vertex}

theorem Budget.nonneg (h : j.Budget B F A) (hτ : 0 < τ) : 0 ≤ A := by
  obtain ⟨w,hw,_,_,ha⟩ := h
  exact le_trans (sum_nonneg fun i _ ↦ mul_nonneg (timeSlice_nn (j.step_pos hτ) _) (hw i)) ha

theorem Budget.bill_below (h : j.Budget B F A) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hb : 0 < B) {x : j.Track} (hx : j.activeTrack B x) : -j.fieldBill F x ≤ A := by
  obtain ⟨w,hw,_,hl,ha⟩ := h
  rw [fieldBill,← sum_neg_distrib]
  refine le_trans (sum_le_sum fun i _ ↦ ?_) ha
  have he : -w i ≤ F i (j.tagPosition x i) := hl i _ (inTube.stay hx hb b.side_pos _)
  have hd := timeSlice_step (n:=j.n) (j.step_pos hτ) (by push_cast; rw [j.duration]; exact ht) i
  linarith only [mul_le_mul_of_nonneg_left he (j.step_pos hτ).le,
    mul_le_mul_of_nonneg_right hd (hw i)]

theorem Budget.tube_cap (h : j.Budget B F A) (hτ : 0 < τ) (ht : τ ≤ 1) (hb : 0 < B)
    (y : j.Vertex) (x : j.Track) : j.tubeLaw B y F x ≤ exp A * j.pin y x := by
  have hp : 0 ≤ j.pin y x := pinnedWeight_nn b.side_pos (j.step_pos hτ) _ _
  rw [tubeLaw,tubeBase,mul_comm (exp A)]
  by_cases hx : j.activeTrack B x
  · rw [flag_yes hx,mul_one]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.bill_below hτ ht hb hx)) hp
  rw [flag_no hx,mul_zero,zero_mul]
  exact mul_nonneg hp (exp_pos _).le

theorem Budget.partition_high (h : j.Budget B F A) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hb : 0 < B) (y : j.Vertex) :
    j.tubePartition B y F ≤ exp A * j.walk y := by
  rw [tubePartition,← pin_total,mul_expect]
  exact expect_le_expect fun x _ ↦ h.tube_cap hτ ht hb y x

end PathGrid

end CoulombBEC
