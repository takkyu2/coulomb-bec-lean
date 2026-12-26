module

public import CoulombBEC.PileMoment
public import CoulombBEC.PathEvents

/-!
# Uniform exponential moment of long arrivals at spaced centers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {τ E L B a : ℝ} {z : Q → Site}
    {f : Amp b.N} {F : FieldFn b.N}

theorem grid_far (hb : Bottom b E) (hl : 1 < b.side/2) (hτ : 0 < τ)
    (ht : τ ≤ 1) (hB : 3 ≤ B) (hp : τ*tripCost B ≤ 1) :
    ∀ᶠ j in refinements b τ E F, FarBound b E j.s j.cap j.m j.dyadic B := by
  apply in_refinements.mpr
  refine Eventually.of_forall fun ε ↦ ?_
  filter_upwards [(clock_zero hτ).eventually (hb.admits hl)] with D hd
  have hh := hd.long_tracks hl (clock_steps D) hB (by rw [clock_time]; exact ht)
    (by rw [clock_time]; exact hp)
  filter_upwards [hh] with r hr
  filter_upwards [hr] with m hm
  exact fun _ _ _ ↦ hm

theorem Ground.grid_pile [Nonempty Q] (h : Ground b f) (hF : RealWave F f)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hz : AreaCount b.side L z) (ha : 0 ≤ a) (he : a ≤ 1) :
    ∀ᶠ j in refinements b τ E F, j.terminal (fun X ↦ exp (a*siteTally (halfPile b.side 3 z) X))
      ≤ 3 * exp (a * (pilePrice p L * b.density * Fintype.card Q)) := by
  have hc : Continuous (fun X : Torus b.N ↦ exp (a * siteTally (halfPile b.side 3 z) X)) :=
    (continuous_const.mul (tally_cont (halfPile_cont b.side_pos _ _))).rexp
  refine (grid_terminal (b:=b) hF.lp (hF.mass_eq.trans h.2.2.1) hc).eventually_le_const
    ((h.pile_moment hF p hl hd hz ha he).trans_lt ?_)
  exact mul_lt_mul_of_pos_right (by norm_num) (exp_pos _)

theorem Ground.grid_long_moment [Nonempty Q] (h : Ground b f) (hF : RealWave F f)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hz : AreaCount b.side L z) (hτ : 0 < τ) (ht : τ ≤ 1) (hB : 3 ≤ B)
    (hp : τ*tripCost B ≤ 1) (he : farFactor (areaConstant L) B ≤ 1) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.average (form b.side f)
      (fun y ↦ exp (farCount b.side j.dyadic (halfPile b.side 3 z) y)) ≤
      exp (4 + farFactor (areaConstant L) B * (pilePrice p L * b.density * Fintype.card Q)) := by
  filter_upwards [grid_ready b τ (form b.side f) F,grid_far h.bottom (by linarith) hτ ht hB hp,
    h.grid_pile hF p hl hd hz (farFactor_pos _ _).le he] with j hu hm hg
  refine (hm j.u hu.1.1.1 _ (halfPile_transport b.side_pos z) _
    (AreaCount.census (b:=b) hz).bound).trans ?_
  refine (mul_le_mul_of_nonneg_left hg (exp_pos 2).le).trans ?_
  rw [← mul_assoc,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine (mul_le_mul_of_nonneg_left (show 3 ≤ exp 2 by linarith only [add_one_le_exp 2])
    (exp_pos _).le).trans_eq ?_
  rw [← exp_add]; norm_num

end CoulombBEC
