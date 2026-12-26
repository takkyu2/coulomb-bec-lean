module

public import CoulombBEC.InsertionScore

/-!
# Support and exact reachability on the finite clock
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ B M e : ℝ} {j : PathGrid b τ}
    {a o : j.Vertex} {x : j.Track} {I : Finset (Fin b.N)} {L : j.Layout}

theorem pin_pos_iff (hτ : 0 < τ) :
    0 < j.pin a x ↔ a = -originTrack x 0 := by
  unfold pin pinnedWeight atom
  split
  · next h =>
      exact iff_of_true (mul_pos (j.single_pos hτ _)
        (Nat.cast_pos.mpr Fintype.card_pos)) (sub_eq_zero.mp h)
  · next h =>
      rw [mul_zero]
      exact iff_of_false (lt_irrefl _) (fun he ↦ h (sub_eq_zero.mpr he))

theorem activeTrack.ends (h : j.activeTrack B x) (hb : 0 < B)
    (he : a = -originTrack x 0) :
    siteRadius b.side (meshSite a) ≤ B/128 := by
  have hh := (inTube.scale h hb).ends
  have h₁ : originTrack x (Fin.last (j.n+1)) = 0 := by simp [originTrack]
  rw [h₁,map_zero,zero_sub,siteRadius,← mul_div_right_comm,div_le_iff₀ hb] at hh
  rw [he,map_neg,siteRadius]
  linarith only [hh]

theorem Layout.pins {w : j.Tracks} (hx : L.withPins e I w ≠ 0) (i : Fin b.N) :
    j.pin (L.terminal i-L.initial i) (w i) ≠ 0 := by
  exact prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hx)) i (mem_univ _)

theorem Layout.active {w : j.Tracks} (hx : L.withPins e I w ≠ 0) {i : Fin b.N} (hi : i ∈ I) :
    j.activeTrack (L.radius i) (w i) := bundle_support (right_ne_zero_of_mul hx) _ hi

theorem Layout.reaches (hτ : 0 < τ) {w : j.Tracks} (hx : L.withPins e I w ≠ 0)
    {i : Fin b.N} (hi : i ∈ I) : L.reachable i := by
  have hp := lt_of_le_of_ne (pinnedWeight_nn b.side_pos (j.step_pos hτ) _ _) (L.pins hx i).symm
  exact (L.active hx hi).ends (zero_lt_one.trans_le (L.pos i)) ((pin_pos_iff hτ).mp hp)

theorem Fine.available (h : j.Fine M) (hl : 1 ≤ b.side) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hu : τ ≤ tubeTime) (hb : 1 ≤ B) (ha : siteRadius b.side (meshSite a) ≤ B/128) :
    ∃ x, 0 < j.pin a x ∧ j.activeTrack B x := by
  have hp := lt_of_lt_of_le (half_pos (h.walk_pos hτ a)) (h.half hl hτ ht hu hb ha)
  by_contra! hn
  refine (not_le_of_gt hp) ((expect_le_expect (g:=fun _ ↦ (0:ℝ)) fun x _ ↦ ?_).trans_eq (by simp))
  rcases le_or_gt (j.pin a x) 0 with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg h (flag_nn _)
  simp [tubeBase,hn x h]

end PathGrid

end CoulombBEC
