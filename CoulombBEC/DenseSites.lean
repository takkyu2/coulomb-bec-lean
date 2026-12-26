module

public import CoulombBEC.FieldAmplitude
public import CoulombBEC.RareAlternatives
public import CoulombBEC.RegionalEstimate

/-!
# Exponential bound for simultaneous excessive local density
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {L : ℝ} {z : Q → Site}
    {ψ : Amp b.N} {F : FieldFn b.N}

def areaDensityPrice (p : Pricing) (L : ℝ) :=
  censusPrice p.s (areaConstant L) (areaConstant L) 1

def massLevel (p : Pricing) (L : ℝ) := 1 + |areaDensityPrice p L| * volumeHalf

theorem massLevel_pos (p : Pricing) (L : ℝ) : 0 < massLevel p L :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (abs_nonneg _) volumeHalf_pos.le)

theorem density_sum (z : Q → Site) (X : Torus b.N) :
    (∑ q, localDensity b (z q) X) * b.density = siteTally (halfPile b.side 3 z) X := by
  unfold localDensity siteTally halfPile
  rw [← sum_div,div_mul_cancel₀ _ b.density_pos.ne',sum_comm]

theorem Ground.dense_sites [Nonempty Q] (h : Ground b ψ) (hF : RealWave F ψ)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (ha : AreaCount b.side L z) :
    (positionLaw F).real {X | ∀ q, massLevel p L ≤ localDensity b (z q) X} ≤
      Real.exp (-(2*b.density*Fintype.card Q)) := by
  let w := halfPile b.side 3 z
  have hw := (ha.census (b:=b))
  have hm := h.census_moment hF p.short p.small p.gain hl hd hw (zero_le_one)
  let V := fun X : Torus b.N ↦ 1 * siteTally w X -
    areaDensityPrice p L * b.density * physicalMass b.side w
  have hc : Continuous V := (continuous_const.mul (tally_cont hw.cont)).sub continuous_const
  have he : MeasurableSet {X | ∀ q, massLevel p L ≤ localDensity b (z q) X} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q ↦ measurableSet_le measurable_const
      (localDensity_cont b _).measurable
  rw [hF.prob_event he]
  refine exp_gain_tail hF.lp hc hm he ?_
  intro X hX
  have ha₁ := mul_le_mul_of_nonneg_right (sum_le_sum (s:=univ)
    (fun q _ ↦ hX q)) b.density_pos.le
  rw [density_sum, sum_const, card_univ, nsmul_eq_mul,massLevel] at ha₁
  have hn : 0 ≤ physicalMass b.side w :=
    mul_nonneg (pow_nonneg b.side_pos.le _) (integral_nonneg fun _ ↦ halfPile_nn b.side_pos ..)
  have ha₂ := mul_le_mul (mul_le_mul_of_nonneg_right
    (le_abs_self (areaDensityPrice p L)) b.density_pos.le)
    (halfPile_volume b.side_pos z) hn (mul_nonneg (abs_nonneg _) b.density_pos.le)
  unfold V w
  linarith only [ha₁,ha₂]

end CoulombBEC
