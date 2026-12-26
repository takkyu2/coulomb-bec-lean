module

public import CoulombBEC.TransverseContact

/-!
# Endpoint correction controlled by the same inverse-square sum
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

open Sway

variable {n m k : ℕ} [NeZero n] {g : Gate} {b : Box} (C : Corridor g b n m)

theorem ends_sq (hk : width k ≤ m+1) :
    C.endsFee^2 ≤ C.core + Sway.spread k := by
  have hv : 0 ≤ Sway.spread k := by unfold Sway.spread; positivity
  rw [endsFee,decay,pow_one,div_pow,one_pow]
  change decay 2 C.outside ≤ _
  unfold outside Curve.endGap
  rcases min_choice ((C.left C.flat).gap (C.right C.flat) 0)
    (min ((C.left C.flat).gap (C.right C.flat) (m+1)) ((m:ℝ)+1)) with h|h
  · rw [h]
    exact (C.at_level (Nat.zero_le _)).trans (le_add_of_nonneg_right hv)
  rw [h]
  rcases min_choice ((C.left C.flat).gap (C.right C.flat) (m+1)) ((m:ℝ)+1) with he|he
  · rw [he]
    exact (C.at_level le_rfl).trans (le_add_of_nonneg_right hv)
  rw [he]
  apply le_add_of_nonneg_of_le C.core_nn
  rw [decay,Sway.spread]
  have h : (width k:ℝ) ≤ m+1 := by exact_mod_cast hk
  have ht : (0:ℝ) < width k := by exact_mod_cast (dims k).1
  refine (one_div_le_one_div_of_le (pow_pos ht 2)
    (pow_le_pow_left₀ ht.le (by linarith) 2)).trans ?_
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) k]) (sq_nonneg _)

theorem close_exit (h : C.one.exitCell = C.two.exitCell) :
    1 ≤ C.core := by
  have hf := C.at_level (i:=m+1) le_rfl
  rw [Curve.gap,left,right,C.stay,C.stay,show C.one.lifted (m+1) 0 =
    C.two.lifted (m+1) 0 from h] at hf
  simpa [spatial,siteRadius,decay] using hf

end Corridor

end CoulombBEC
