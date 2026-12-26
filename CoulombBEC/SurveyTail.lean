module

public import CoulombBEC.SurveyCost

/-!
# Exponential suppression when every occupied pocket has a large signed reading
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}
    {K B c : ℝ} {g : Site → ℝ} {ψ : Amp b.N} {F : FieldFn b.N}

def surveyFraction (c : ℝ) := c / (1+c) / 4
def surveyExpense (s K : ℝ) :=
  surveyFee + K + censusFee s K K (surveyTax K + 2*surveySlope K) * K
def surveyLevel (s K c : ℝ) := 1 + |16*surveyExpense s K / surveyFraction c|

theorem surveyFraction_pos (hc : 0 < c) : 0 < surveyFraction c := by
  unfold surveyFraction
  positivity

theorem surveyLevel_one (s K c : ℝ) : 1 ≤ surveyLevel s K c :=
  le_add_of_nonneg_right (abs_nonneg _)

theorem surveyLevel_price (hc : 0 < c) (hb : surveyLevel s K c ≤ B) :
    surveyExpense s K ≤ B/16 * surveyFraction c := by
  have ht : 16*surveyExpense s K / surveyFraction c ≤ B :=
    (le_abs_self _).trans ((le_add_of_nonneg_left zero_le_one).trans hb)
  linarith only [(div_le_iff₀ (surveyFraction_pos hc)).mp ht]

theorem pocketMass_high (hc : 0 < c) {z : Site} {X : Torus b.N}
    (hx : c*b.density ≤ pocketCount b z X) :
    4 * surveyFraction c * b.density ≤ pocketMass b z X := by
  have hd := b.density_pos
  have hn := pocketCount_nn z X
  rw [pocketMass,le_div_iff₀ (by positivity),surveyFraction]
  field_simp
  linarith only [hx]

theorem surveyMass_high (hc : 0 < c) (hb : 1 ≤ B) {X : Torus b.N}
    (he : ∀ q, c*b.density ≤ pocketCount b (z q) X ∧ B ≤ |cloudMeter b a e q X|) :
    2 * (surveyFraction c * b.density * Fintype.card Q) ≤
      surveyMass b z (surveyField b a e B) X := by
  have hh (q : Q) := mul_le_mul (pocketMass_high hc (he q).1) (readTilt_high hb (he q).2)
    (by norm_num) (pocketMass_nn _ _)
  refine le_trans ?_ (sum_le_sum (s:=univ) fun q _ ↦ hh q)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem Ground.survey_moment (h : Ground b ψ) (hF : RealWave F ψ)
    (m : SpatialRule b s a μ) (hg : innerGain s) (hd : 1 ≤ b.density)
    (w : Survey b z a μ e g K) (hc : 0 < c) (hb : surveyLevel s K c ≤ B) :
    expect F (fun X ↦ Real.exp (surveyMass b z (surveyField b a e B) X -
      surveyFraction c * b.density * Fintype.card Q)^2) ≤ 1 := by
  have hB := (surveyLevel_one ..).trans hb
  have h₀ := zero_lt_one.trans_le hB
  refine h.census_budget hF m.short m.small hg m.large hd w.census w.nonneg
    (show 0 < B/16 by positivity) (survey_smooth (w.field hB) m.rad1 z) (w.derivative hB m.rad1)
    (w.form hB hd m hg h.bottom) ?_
  have h₁ := mul_le_mul_of_nonneg_left w.volume
    (mul_nonneg (censusFee_nn m.short w.census.k w.census.k w.nonneg) b.density_pos.le)
  have h₂ := mul_le_mul_of_nonneg_right (surveyLevel_price hc hb)
    (mul_nonneg b.density_pos.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q)))
  unfold surveyExpense at h₂
  linarith only [h₁,h₂]

theorem Ground.survey_tail (h : Ground b ψ) (hF : RealWave F ψ)
    (m : SpatialRule b s a μ) (hg : innerGain s) (hd : 1 ≤ b.density)
    (w : Survey b z a μ e g K) (hc : 0 < c) (hb : surveyLevel s K c ≤ B)
    {D : Set (Torus b.N)} (hD : MeasurableSet D)
    (he : ∀ X ∈ D, ∀ q, c*b.density ≤ pocketCount b (z q) X ∧ B ≤ |cloudMeter b a e q X|) :
    (∫ X in D, ‖F X‖^2) ≤
      Real.exp (-(2 * (surveyFraction c * b.density * Fintype.card Q))) := by
  have hB := (surveyLevel_one ..).trans hb
  refine exp_gain_tail hF.lp (((survey_smooth (w.field hB) m.rad1 z).cont
    b.side_pos).sub continuous_const) (h.survey_moment hF m hg hd w hc hb) hD ?_
  intro X hX
  rw [Pi.sub_apply]
  linarith only [surveyMass_high hc hB (he X hX)]

end CoulombBEC
