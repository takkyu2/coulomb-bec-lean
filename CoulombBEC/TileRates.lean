module

public import CoulombBEC.TileScales

/-!
# Logarithmic loss for transverse inverse-square decay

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

def charges (a b : ℝ) (d : ℕ) : Set ℝ :=
  insert a {x | ∃ k, 2*span k ≤ d ∧ x = b*((k:ℝ)+1) / (width k : ℝ)^2}

def rate (a b : ℝ) (d : ℕ) := sInf (charges a b d)

variable {a b z : ℝ} {d k : ℕ}

theorem to_rate (ha : z ≤ a)
    (hb : ∀ k, 2*span k ≤ d → z ≤ b*((k:ℝ)+1) / (width k : ℝ)^2) :
    z ≤ rate a b d := by
  refine le_csInf ⟨a,Or.inl rfl⟩ ?_
  rintro x (rfl|⟨k,hk,rfl⟩)
  · exact ha
  · exact hb k hk

theorem rate_nn (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) : 0 ≤ rate a b d :=
  to_rate ha fun _ _ => div_nonneg (by positivity) (by positivity)

theorem charges_bdd (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) : BddBelow (charges a b d) := by
  refine ⟨0,?_⟩
  rintro _ (rfl|⟨k,hk,rfl⟩)
  · exact ha
  · exact div_nonneg (by positivity) (by positivity)

theorem rate_le (ha : 0 ≤ a) (hb : 0 ≤ b) (d : ℕ) : rate a b d ≤ a :=
  csInf_le (charges_bdd ha hb _) (Or.inl rfl)

theorem rate_interval (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 2*span k ≤ d) :
    rate a b d ≤ b*((k:ℝ)+1) / (width k : ℝ)^2 :=
  csInf_le (charges_bdd ha hb _) (Or.inr ⟨_,hk,rfl⟩)

def interval (a b : ℝ) (k : ℕ) : ℝ :=
  (2*(span (k+1):ℝ)-2*(span k:ℝ))*min a (b*((k:ℝ)+1)/(width k:ℝ)^2)

theorem horizon (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    ∑ i ∈ range (2*span k), rate a b i ≤ 2*a + ∑ j ∈ range k, interval a b j := by
  induction k with
  | zero =>
    apply (sum_le_sum (s := range (2*span 0)) (fun i _ => rate_le ha hb i)).trans
    norm_num [span]
  | succ k ih =>
    have h : 2*span k ≤ 2*span (k+1) := by
      unfold span
      rw [pow_succ]
      omega
    rw [← Nat.add_sub_of_le h,sum_range_add,sum_range_succ,← add_assoc]
    apply add_le_add ih
    apply (sum_le_sum (s := range (2*span (k+1)-2*span k)) (fun i _ =>
      le_min (rate_le ha hb (2*span k+i)) (rate_interval ha hb (Nat.le_add_right (2*span k) i)))).trans
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub h,interval]
    push_cast
    exact le_rfl

end Sway

end CoulombBEC
