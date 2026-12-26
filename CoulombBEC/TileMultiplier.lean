module

public import CoulombBEC.TileExpansion

/-!
# Average product for the free displacement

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

variable {w n s d v : ℕ} {z : Floor n} {R : ℕ → ℝ} {C : ℝ}
  {F : ℕ → Score w n} {f : Draw w → ℝ}

def Cost (R : ℕ → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ d, 1+(∑ i ∈ range d, R i)*C ≤ C

theorem forward (hC : Cost R C)
    (hF : ∀ i < d, Quote (s+i) R (F (s+i))) (hv : v ≤ s)
    (hf : ∀ x, 0 ≤ f x) (he : Behind s f) (z : Floor n) :
    uniform (fun Y => f Y * multiplier (fun j => fixAt v z (F j)) s d Y) ≤ C * uniform f := by
  induction d using Nat.strong_induction_on generalizing s f with
  | ind d ih =>
    have hui := uniform_nonneg hf
    let B := fun j => fixAt v z (F j)
    let H := fun i Y => f Y * B (s+i) Y
    have heq : (fun Y => f Y * multiplier B s d Y) = f +
        (fun Y => ∑ i ∈ range d, H i Y * multiplier B (s+i+1) (d-(i+1)) Y) := by
      ext Y
      simp only [expand_right B s d,Pi.add_apply,mul_add,mul_one,mul_sum,H,mul_assoc]
    rw [heq,map_add,uniform_sum (range d) (fun i Y => H i Y *
      multiplier B (s+i+1) (d-(i+1)) Y)]
    have hi : ∀ i < d, uniform (fun Y => H i Y * multiplier B (s+i+1) (d-(i+1)) Y)
        ≤ R i * (C*uniform f) := by
      intro i hi
      have ht := hF i hi
      have hu : ∀ q < d-(i+1), Quote (s+i+1+q) R (F (s+i+1+q)) := by
        intro q hq
        rw [show s+i+1+q = s+(i+1+q) by omega]
        exact hF _ (by omega)
      have hb : Behind (s+i+1) (H i) := by
        intro p hp Y u
        unfold H B
        rw [he p (by omega),ht.behind le_rfl (by omega : v ≤ s+i+1) p hp]
      apply (ih _ (by omega) hu (by omega) (fun Y => mul_nonneg (hf Y) (ht.nn Y _)) hb).trans
      have hd := ht.after hv (by omega) f z hf he
      rw [Nat.add_sub_cancel_left] at hd
      exact (mul_le_mul_of_nonneg_left hd hC.1).trans (le_of_eq (by ring))
    apply (add_le_add_right (sum_le_sum fun i h => hi i (mem_range.mp h)) _).trans
    rw [← sum_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (hC.2 d) hui]
theorem plain (hC : Cost R C) (hF : ∀ i < d, Quote i R (F i)) (z : Floor n) :
    uniform (multiplier (fun j Y => F j Y z) 0 d) ≤ C := by
  have h := forward (F := F) (d := d) hC
    (fun i hi => by rw [zero_add]; exact hF i hi) (le_refl 0)
    (fun _ => zero_le_one) (fun _ _ _ _ => rfl) z
  have he : (fun j => fixAt 0 z (F j)) = (fun j Y => F j Y z) := by
    funext j Y
    rw [fixAt,drift_zero,sub_zero]
  simpa only [he,sub_zero,one_mul,uniform_const,mul_one] using h

end Sway

end CoulombBEC
