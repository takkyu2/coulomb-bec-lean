module

public import CoulombBEC.DipoleFee

/-!
# The energy gain reads all sites of large field and positive occupancy
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}
variable {B E : ℝ} {H : Torus b.N → ℝ}

def surveyMass (b : Box) (z : Q → Site) (u : Q → Torus b.N → ℝ) (X : Torus b.N) :=
  ∑ q, pocketMass b (z q) X * u q X^2

omit [Fintype Q] in
theorem SpatialRule.payment (m : SpatialRule b s a μ) (hb : 0 ≤ B)
    (he : ∀ q X, B * u q X^2 ≤ u q X * cloudMeter b a e q X)
    (z : Q → Site) (q : Q) (X : Torus b.N) :
    B/8 * (pocketMass b (z q) X * u q X^2) ≤
      totalPulse (dipoleCoeff b z a μ u X) q * cloudMeter b a e q X := by
  have hh (i : Fin b.N) :
      pocketMark b (z q) i X^2 * (B * u q X^2 / 2) ≤
        dipoleCoeff b z a μ u X i q * cloudMeter b a e q X := by
    rw [dipoleCoeff,div_mul_eq_mul_div,le_div_iff₀ (m.mass_pos _)]
    rw [mul_assoc (pocketMark b (z q) i X^2)]
    refine (mul_le_mul_of_nonneg_left (show B * u q X ^ 2 / 2 *
      sampleMass b.side a μ 1 (site X i) ≤ u q X * cloudMeter b a e q X from
      (mul_le_mul_of_nonneg_left (m.norm1 (site X i)).2
        (div_nonneg (mul_nonneg hb (sq_nonneg (u q X))) zero_le_two)).trans
          (by linarith only [he q X])) (sq_nonneg (pocketMark b (z q) i X))).trans_eq ?_
    ring
  rw [totalPulse,sum_mul]
  refine le_trans ?_ (sum_le_sum fun i _ ↦ hh i)
  rw [← sum_mul,pocketMark_sum]
  exact le_of_eq (by ring)

theorem Bottom.survey (h : Bottom b E) (m : SpatialRule b s a μ) (hg : innerGain s)
    (hd : 1 ≤ b.density) (p : CloudDipoles b z a μ e) (hu : ProbeTilt b u)
    (hb : 0 ≤ B) (he : ∀ q X, B * u q X^2 ≤ u q X * cloudMeter b a e q X)
    (hc : Continuous H)
    (hw : ∀ X, 2*H X + (nearbyFee * markFoot b z X + surveyFee * b.density * Fintype.card Q +
      4*b.density * (∑ q, realDir b.side (u q) X) +
      b.density*(∑ q, ∑ r, mutualProbes b.side a e q r)) ≤ B/8 * surveyMass b z u X) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) - H) := by
  refine h.probe_floor (p.perturb m hd hu) m hg hc (fun X ↦ ?_)
  refine ((add_le_add le_rfl (p.fee m hd hu X)).trans (hw X)).trans ?_
  rw [surveyMass,mul_sum]
  exact sum_le_sum fun q _ ↦ m.payment hb he z q X

end CoulombBEC
