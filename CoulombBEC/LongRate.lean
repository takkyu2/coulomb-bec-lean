module

public import CoulombBEC.LongMoment
public import CoulombBEC.LongHits

/-!
# A volume-independent large deviation bound for the number of long arrivals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {τ R a L B : ℝ} {z : Q → Site}
    {f : Amp b.N} {F : FieldFn b.N} {p : Pricing}

structure TripRule (p : Pricing) (L R a B : ℝ) : Prop where
  level : 3 ≤ B
  small : farFactor (areaConstant L) B ≤ 1
  pay : farFactor (areaConstant L) B * pilePrice p L ≤ tripRate R a

theorem tripRule_exists (p : Pricing) (L : ℝ) (hR : 0 ≤ R) (ha : 0 < a) :
    ∃ B, TripRule p L R a B := by
  have hh : Tendsto (farFactor (areaConstant L)) atTop (𝓝 0) := by
    unfold farFactor
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (exp 1 * exp (areaConstant L) * 288)
  have ht : Tendsto (fun x ↦ farFactor (areaConstant L) x * pilePrice p L) atTop (𝓝 0) := by
    simpa using hh.mul_const (pilePrice p L)
  apply Eventually.exists (f:=atTop)
  filter_upwards [eventually_ge_atTop 3,hh.eventually_le_const zero_lt_one,
    ht.eventually_le_const (tripRate_pos hR ha)] with x hx hm ht'
  exact ⟨hx,hm,ht'⟩

theorem Ground.long_arrivals [Nonempty Q] (h : Ground b f) (hF : RealWave F f)
    (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hz : AreaCount b.side L z)
    (hR : 0 ≤ R) (ha : 0 < a) (hb : TripRule p L R a B)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hp : τ*tripCost B ≤ 1)
    (hd' : 2 ≤ tripRate R a * b.density) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.chance (form b.side f)
      (fun y ↦ a*b.density*Fintype.card Q ≤ ∑ q, j.longHits R (z q) y) ≤
      exp (-(tripRate R a*b.density*Fintype.card Q)) := by
  filter_upwards [grid_ready b τ (form b.side f) F,
    h.grid_long_moment hF p hl hd hz hτ ht hb.level hp hb.small] with j hj he
  refine (hj.1.1.markov hτ _ _ _ (fun y hy ↦ long_threshold j hR z hy)).trans
    ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  have hh : 1 ≤ (Fintype.card Q:ℝ) := by exact_mod_cast Fintype.card_pos (α:=Q)
  have hm := mul_le_mul_of_nonneg_right hb.pay (show 0 ≤ b.density*Fintype.card Q from
    mul_nonneg b.density_pos.le (Nat.cast_nonneg _))
  have hk := le_trans hd' (le_mul_of_one_le_right (mul_pos (tripRate_pos hR ha)
    b.density_pos).le hh)
  linarith only [hm,hk]

end CoulombBEC
