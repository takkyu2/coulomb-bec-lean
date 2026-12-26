module

public import CoulombBEC.SoftReading
public import CoulombBEC.CensusBudget

/-!
# Energy and gradient bounds with one common weight for a family of probes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}
    {K B c : ℝ} {g : Site → ℝ} {ψ : Amp b.N} {F : FieldFn b.N}

def surveyField (b : Box) (a : J → Site) (e : Q → J → ℝ) (B : ℝ) :=
  fun q ↦ readTilt B (cloudMeter b a e q)

def surveyTax (K : ℝ) := (nearbyFee+16)*K
def surveySlope (K : ℝ) := (16*bumpExpense (1/8)+32)*K

structure Survey (b : Box) (z : Q → Site) (a : J → Site) (μ : J → ℝ)
    (e : Q → J → ℝ) (g : Site → ℝ) (K : ℝ) : Prop extends CloudDipoles b z a μ e where
  census : Census b.side K K g
  volume : physicalMass b.side g ≤ K * Fintype.card Q
  cover : ∀ X : Torus b.N, markFoot b z X ≤ K * siteTally g X
  smooth : ∀ q, BoxSmooth b.side (cloudMeter b a e q)
  grad : ∀ X, b.density^2 * jointDir b.side (cloudMeter b a e) X ≤ K * siteTally g X
  interactions : ∑ q, ∑ r, mutualProbes b.side a e q r ≤ K * Fintype.card Q

namespace Survey
variable (w : Survey b z a μ e g K)
include w

theorem nonneg : 0 ≤ surveyTax K + 2*surveySlope K := by
  have := zero_le_one.trans w.census.k
  have := nearbyFee_nn
  have := bumpExpense_nn (1/8)
  unfold surveyTax surveySlope
  positivity

theorem field (hb : 1 ≤ B) : ProbeTilt b (surveyField b a e B) := readTilt_valid hb w.smooth

theorem scaled (hb : 1 ≤ B) (X : Torus b.N) :
    b.density^2 * jointDir b.side (surveyField b a e B) X ≤ 4 * K * siteTally g X := by
  refine (mul_le_mul_of_nonneg_left (readTilt_joint hb w.smooth X)
    (sq_nonneg b.density)).trans ?_
  linarith only [w.grad X]

theorem price (hb : 1 ≤ B) (hd : 1 ≤ b.density) (X : Torus b.N) :
    b.density * (∑ q, realDir b.side (surveyField b a e B q) X) ≤ 4 * K * siteTally g X :=
  (mul_le_mul (show b.density ≤ b.density^2 by nlinarith only [hd])
    (joint_real b.side (surveyField b a e B) X) (sum_nonneg fun _ _ ↦ realDir_nn ..)
    (sq_nonneg _)).trans (w.scaled hb X)

theorem derivative (hb : 1 ≤ B) (hl : 1 < b.side/2) (X : Torus b.N) :
    realDir b.side (surveyMass b z (surveyField b a e B)) X ≤ surveySlope K * siteTally g X := by
  refine (w.apart.survey_dir (w.field hb) hl X).trans ?_
  unfold surveySlope
  linarith only [mul_le_mul_of_nonneg_left (w.cover X) (bumpExpense_nn (1/8)),w.scaled hb X]

theorem form {E : ℝ} (hb : 1 ≤ B) (hd : 1 ≤ b.density)
    (m : SpatialRule b s a μ) (hg : innerGain s) (h : Bottom b E) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) -
      fun X ↦ B/16 * surveyMass b z (surveyField b a e B) X - surveyTax K * siteTally g X -
        (surveyFee+K)*b.density*Fintype.card Q) := by
  have hv := (survey_smooth (w.field hb) m.rad1 z).cont b.side_pos
  refine h.survey m hg hd w.toCloudDipoles (w.field hb) (zero_le_one.trans hb)
    (fun q ↦ readTilt_gain hb _) (((continuous_const.mul hv).sub
      (continuous_const.mul (tally_cont w.census.cont))).sub continuous_const) ?_
  intro X
  have hk := zero_le_one.trans w.census.k
  have hw := markFoot_nn z X
  have h₁ := mul_le_mul_of_nonneg_left (w.cover X) nearbyFee_nn
  have h₂ := mul_le_mul_of_nonneg_left w.interactions b.density_pos.le
  have hn := mul_nonneg (add_nonneg surveyFee_nn hk)
    (mul_nonneg b.density_pos.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card Q)))
  have ht := mul_nonneg (add_nonneg nearbyFee_nn (show (0:ℝ) ≤ 16 by norm_num))
    (hw.trans (w.cover X))
  unfold surveyTax
  linarith only [h₁,h₂,w.price hb hd X,ht,hn]

end Survey

end CoulombBEC
