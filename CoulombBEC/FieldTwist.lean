module

public import CoulombBEC.SurveyTwist
public import CoulombBEC.MarkedSites

/-!
# A bounded error in the test value with a uniform cost of exponential conjugation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] [Nonempty Q] {b : Box} {z : Q → Site} {v : Q → Space}
    {E A L : ℝ} {c : Q → ℝ}

def driftTest (b : Box) (z : Q → Site) (v : Q → Space) (c : Q → ℝ) :=
  linearProbe c (fun q ↦ fieldIncrement b (z q) (v q))

def driftPrice (p : Pricing) (L A : ℝ) :=
  twistPrice p.s (areaConstant L) (A/dipoleUnit)

theorem Bottom.field_twist (h : Bottom b E) (p : Pricing) (hl : 40 < b.side/2)
    (hd : 1 ≤ b.density) (hz : ApartSites b.side z) (ha : AreaCount b.side L z)
    (hv : ∀ q, ‖v q‖ ≤ 1/8) (hc : ∀ q, |c q| ≤ A) :
    ∃ U : Torus b.N → ℝ, BoxSmooth b.side U ∧
      (∀ X, |U X - driftTest b z v c X| ≤ 2*A*Fintype.card Q) ∧
      TestFloor b.side (E - driftPrice p L A * Fintype.card Q / b.density)
        (pairPotential b (greenKernel b.side 1) - realDir b.side U) := by
  have hl' : 1 < b.side/2 := by linarith
  let y := fun q ↦ z q - shiftBy b.side (v q)
  obtain ⟨t,μ,m⟩ := fine_rule p.short p.small hl
  let a := fun j : t ↦ (j:Site)
  let e := fineDiff b a μ z y
  let c' := fun q ↦ c q / dipoleUnit
  have hw := (m.dipoles hz (x₀:=z) (x₁:=y)
    (fun q ↦ by simp) (fun q ↦ radius_probe hl' (z q) (hv q))).survey hl' ha
  have hc' (q) : |c' q| ≤ A/dipoleUnit := by
    unfold c'
    rw [abs_div,abs_of_pos dipoleUnit_pos]
    exact div_le_div_of_nonneg_right (hc q) dipoleUnit_pos.le
  refine ⟨linearProbe c' (cloudMeter b a e),linearProbe_smooth hw.smooth c',?_,
    hw.twist h p hl hd hc'⟩
  intro X
  simp only [linearProbe,driftTest,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [← sum_sub_distrib]
  have h₀ (q : Q) : |c' q * cloudMeter b a e q X - c q * fieldIncrement b (z q) (v q) X| ≤
      2*A := by
    have he : c' q * cloudMeter b a e q X - c q * fieldIncrement b (z q) (v q) X =
        c q * ((fineAverage b a μ X (y q) - smoothPotential b X (y q)) -
          (fineAverage b a μ X (z q) - smoothPotential b X (z q))) := by
      unfold e c'
      rw [fine_read,← mul_assoc,div_mul_cancel₀ _ dipoleUnit_pos.ne']
      unfold fieldIncrement localOffset y
      ring
    rw [he,abs_mul,mul_comm (2:ℝ)]
    exact mul_le_mul (hc q) ((abs_sub _ _).trans ((add_le_add
      (m.sum_error X (y q)) (m.sum_error X (z q))).trans_eq (by norm_num)))
      (abs_nonneg _) ((abs_nonneg _).trans (hc q))
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun q _ ↦ h₀ q).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]))

end CoulombBEC
