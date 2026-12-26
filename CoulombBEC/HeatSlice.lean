module

public import CoulombBEC.FreeTrackLaw

/-!
# Summing the three-dimensional heat kernel square-root singularity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {s t : ℝ} {n T : ℕ}

def sliceRoot (t : ℝ) := √(√t)
def bridgeSlice (s : ℝ) (n : ℕ) := s / sliceRoot (n*s)^3

theorem slice_sq (t : ℝ) : sliceRoot t^2 = √t := sq_sqrt (sqrt_nonneg _)
theorem slice_fourth (ht : 0 ≤ t) : sliceRoot t^4 = t := by
  rw [show (4:ℕ)=2*2 by rfl,pow_mul,slice_sq t,sq_sqrt ht]

theorem sliceRoot_pos (ht : 0 < t) : 0 < sliceRoot t := sqrt_pos.mpr (sqrt_pos.mpr ht)
theorem bridgeSlice_nn (hs : 0 < s) (n : ℕ) : 0 ≤ bridgeSlice s n := by
  unfold bridgeSlice sliceRoot
  positivity

theorem slice_mono (h : s ≤ t) : sliceRoot s ≤ sliceRoot t := sqrt_le_sqrt (sqrt_le_sqrt h)

theorem slice_gap (hs : 0 < s) (n : ℕ) :
    bridgeSlice s (n+1) ≤ 4 * (sliceRoot (((n+1:ℕ):ℝ)*s) - sliceRoot (n*s)) := by
  let a := sliceRoot (n*s)
  let b := sliceRoot (((n+1:ℕ):ℝ)*s)
  have h₁ : 0 ≤ a := sqrt_nonneg _
  have h₂ : 0 < b := sliceRoot_pos (by positivity)
  have hx : a ≤ b := slice_mono (by push_cast; linarith)
  have h₃ : a^2 ≤ b^2 := pow_le_pow_left₀ h₁ hx 2
  have hd : s = (b-a)*(b+a)*(b^2+a^2) := by
    have h₄ : a^4 = n*s := slice_fourth (by positivity)
    have h₅ : b^4 = ((n+1:ℕ):ℝ)*s := slice_fourth (by positivity)
    push_cast at h₅
    linarith only [h₄,h₅]
  change s/b^3 ≤ 4*(b-a)
  rw [div_le_iff₀ (by positivity),hd]
  calc
    _ ≤ (b-a)*(b+b)*(b^2+b^2) := by gcongr
    _ = _ := by ring

theorem slice_total (hs : 0 < s) (T : ℕ) :
    (∑ n ∈ Icc 1 T, bridgeSlice s n) ≤ 4 * sliceRoot (T*s) := by
  induction T with
  | zero => simp [sliceRoot]
  | succ T ih =>
    have he : Icc (1:ℕ) (T+1) = insert (T+1) (Icc 1 T) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp)]
    linarith only [slice_gap hs T,ih]

theorem slices_le {I : Type} (u : Finset I) {d : I → ℕ} (hs : 0 < s) (ht : T*s ≤ 1)
    (hd : ∀ i ∈ u, d i ∈ Icc 1 T) (hi : Set.InjOn d (u:Set I)) :
    (∑ i ∈ u, bridgeSlice s (d i)) ≤ 4 := by
  rw [← sum_image hi]
  refine (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hd)
    (fun n _ _ ↦ bridgeSlice_nn hs n)).trans ((slice_total hs T).trans ?_)
  simpa [sliceRoot] using mul_le_mul_of_nonneg_left (slice_mono ht) (by norm_num : (0:ℝ) ≤ 4)

end CoulombBEC
