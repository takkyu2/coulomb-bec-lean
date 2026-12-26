module

public import CoulombBEC.SlabGuide
public import CoulombBEC.TransverseLimit
public import CoulombBEC.PathProduct

/-!
# Scattering from a uniform array of starting or ending cells
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n m k : ℕ} [NeZero n]

theorem anchor_bound {r : Square k → Floor n} (hr : Function.Injective r)
    (a x : Floor n) : (𝔼 z, fall a (r z + x)) ≤ spread k := by
  rw [expect_eq_sum_div_card,card_univ,square_size,Nat.cast_pow,spread]
  exact div_le_div_of_nonneg_right (image_mass (r:=fun z ↦ r z+x)
    (fun _ _ he ↦ hr (add_right_cancel he)) (square_size k) a) (sq_nonneg _)

namespace Frame

variable (P : Frame n m k)

theorem anchor (a x : Floor n) {i : ℕ} (hi : time m i ≤ width k) :
    (𝔼 z : Tickets k, fall a (P.guide z i + x)) ≤ spread k := by
  rw [avg_pair]
  rcases le_total i (m+1-i) with h | h
  · rw [time,min_eq_left h] at hi
    simp only [P.guide_start _ hi,Finset.expect_const univ_nonempty]
    exact anchor_bound P.base_injective a x
  rw [time,min_eq_right h] at hi
  apply expect_le univ_nonempty
  intro z _
  simp only [P.guide_end _ hi]
  exact anchor_bound P.tip_injective a x

theorem probe_mean (a : Floor n) {i : ℕ} :
    (𝔼 p : Pick m k, fall a ((P.lane p).trace i)) ≤ down k (time m i) := by
  rw [avg_pair]
  simp only [lane]
  have h : (𝔼 z : Tickets k, 𝔼 Y : Draw (m+1),
      fall a (P.guide z i + drift n Y (time m i))) ≤ costRate (time m i) := by
    apply expect_le univ_nonempty
    intro z _
    exact probe_decay _ _ (min_le_right _ _ |>.trans (Nat.sub_le ..))
      (P.size.trans (Nat.div_le_self ..))
  unfold down
  split
  · rename_i hi
    refine le_min ?_ h
    rw [Finset.expect_comm]
    exact expect_le univ_nonempty fun Y _ ↦ P.anchor a (drift n Y (time m i)) hi
  exact h

end Frame

end Sway

end CoulombBEC
