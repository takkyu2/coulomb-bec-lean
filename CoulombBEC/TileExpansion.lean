module

public import CoulombBEC.TileCost

/-!
# Expansion at first marked index

Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean
(BH/ChoicesOfPaths.lean, commit 7a1e0cbc6633c42036516b65c4211b0ca1f0aad2,
blob 39189a8a4f819821d2c433f6269b2048c65e4f12; Apache License 2.0, see LICENSE).
Modified for square inverse distance on the periodic continuum grid.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {Ω : Type}

def multiplier (F : ℕ → Ω → ℝ) (s d : ℕ) (Y : Ω) : ℝ :=
  ∏ i ∈ range d, (1 + F (s+i) Y)
theorem expand_right (F : ℕ → Ω → ℝ) (s d : ℕ) (Y : Ω) :
    multiplier F s d Y =
      1 + ∑ i ∈ range d, F (s+i) Y * multiplier F (s+i+1) (d-(i+1)) Y := by
  induction d generalizing s with
  | zero => simp [multiplier]
  | succ d ih =>
    have he : multiplier F s (d+1) Y = multiplier F (s+1) d Y * (1+F s Y) := by
      rw [multiplier,prod_range_succ',add_zero]
      congr 1
      apply prod_congr rfl
      intro i _
      rw [show s+(i+1) = s+1+i by omega]
    rw [he,sum_range_succ',← add_assoc]
    have hx : ∑ i ∈ range d, F (s+(i+1)) Y * multiplier F (s+(i+1)+1) (d+1-(i+1+1)) Y =
        ∑ i ∈ range d, F (s+1+i) Y * multiplier F (s+1+i+1) (d-(i+1)) Y := by
      apply sum_congr rfl
      intro i _
      rw [show s+(i+1) = s+1+i by omega,Nat.add_sub_add_right]
    rw [hx,← ih,add_zero,Nat.add_sub_add_right,Nat.sub_zero]
    ring

theorem multiplier_nn {F : ℕ → Ω → ℝ} {s d : ℕ} {Y : Ω}
    (h : ∀ i < d, 0 ≤ F (s+i) Y) : 0 ≤ multiplier F s d Y :=
  prod_nonneg fun i hi => add_nonneg zero_le_one (h i (mem_range.mp hi))

end Sway

end CoulombBEC
