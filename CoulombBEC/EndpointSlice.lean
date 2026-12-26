module

public import CoulombBEC.PinnedSection

/-!
# Summable time weights from the closer endpoint
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B C : ℝ} {m : ℕ+} {n T : ℕ} {y : Cell m.val}

def timeSlice (s : ℝ) (i : Fin n) :=
  bridgeSlice s (i.val+1) + bridgeSlice s (i.rev.val+1)

theorem timeSlice_nn (hs : 0 < s) (i : Fin n) : 0 ≤ timeSlice s i :=
  add_nonneg (bridgeSlice_nn hs _) (bridgeSlice_nn hs _)

theorem timeSlice_total (hs : 0 < s) (ht : ((n+1:ℕ):ℝ)*s ≤ 1) :
    (∑ i : Fin n, timeSlice s i) ≤ 8 := by
  have hh : (∑ i : Fin n, bridgeSlice s (i.val+1)) ≤ 4 := by
    refine slices_le (d:=fun i : Fin n ↦ i.val+1) _ hs ht (fun i _ ↦ mem_Icc.mpr (by omega)) ?_
    intro i _ j _ hij
    dsimp only at hij
    omega
  have he := Fintype.sum_equiv Fin.revPerm (fun i : Fin n ↦ bridgeSlice s (i.rev.val+1))
    (fun i ↦ bridgeSlice s (i.val+1)) (fun _ ↦ rfl)
  unfold timeSlice
  simp only [sum_add_distrib,he]
  linarith only [hh]

theorem bridgeSlice_small (hs : 0 < s) (i : Fin n) :
    bridgeSlice s (i.val+1) ≤ sliceRoot s := by
  have hh : s ≤ ((i.val+1:ℕ):ℝ)*s := by push_cast; nlinarith
  have hp := sliceRoot_pos hs
  rw [bridgeSlice,div_le_iff₀ (pow_pos (sliceRoot_pos (hs.trans_le hh)) 3)]
  refine le_trans (b:=sliceRoot s * sliceRoot s ^ 3) ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hp.le (slice_mono hh) _) hp.le)
  linarith only [slice_fourth hs.le]

theorem split_time (hs : 0 < s) (i : Fin n) :
    ∃ d k, k ∈ halfTimes n ∧ timeOf d k = i ∧ bridgeSlice s (k.val+1) ≤ timeSlice s i := by
  rcases half_covers i with h|h
  · exact ⟨false,i,h,rfl,le_add_of_nonneg_right (bridgeSlice_nn hs _)⟩
  exact ⟨true,i.rev,h,by simp [timeOf],le_add_of_nonneg_left (bridgeSlice_nn hs _)⟩

end CoulombBEC
