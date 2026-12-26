module

public import CoulombBEC.CombinedResidual

/-!
# Square integrability of the limiting incidence with an explicit per particle cost
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {F : FieldFn b.N}

def ballExpense (d R : ℝ) :=
  marginalConstant 2 * (4*π*R) / d + marginalConstant 3 * (2*π*R^2)^2

def rimExpense (d R : ℝ) :=
  marginalConstant 2 * (4*π*((R/4)⁻¹-R⁻¹)) / d + marginalConstant 3 * (4*π*(R-R/4))^2

def shortExpense (d R : ℝ) :=
  4 * (ballExpense d R + rimExpense d R + 4 * (spillCost * R^2) + tailExpense d R)

def shortPower (b : Box) (R : ℝ) (X : Torus b.N) :=
  ∑ i, shortRow b R i X ^ 2

theorem annKernel_meas (ℓ δ R : ℝ) : Measurable (annKernel ℓ δ R) :=
  ((show Measurable (fun r : ℝ ↦ (r^2)⁻¹) by fun_prop).indicator measurableSet_Ioc).comp
    (siteRadius_cont ℓ).measurable

theorem shortRow_meas (b : Box) (R : ℝ) (i : Fin b.N) :
    Measurable (shortRow b R i) := by
  have hm : Measurable (spillRow b R i) := Finset.measurable_fun_sum _
    (fun j _ ↦ spill_meas (b:=b) R i j)
  have ht : Measurable (tailSlice b.side R) :=
    measurable_const.mul ((annKernel_meas b.side R (b.side/4)).pow_const 2 |>.add measurable_const)
  exact (((incident_meas (ballKernel_meas _ _ _) i).add
    (incident_meas (annKernel_meas _ _ _) i)).add (measurable_const.mul hm) |>.add
      (incident_meas ht i)).div_const _

theorem four_squares (x y z t : ℝ) :
    (x+y+z+t)^2 ≤ 4*(x^2+y^2+z^2+t^2) := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg (z-t),sq_nonneg (x+y-(z+t))]

theorem Ground.short_power (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hr : 0 < R) (hs : R < b.side/8) :
    IntBudget (positionLaw F) (shortPower b R) (b.N * shortExpense b.density R) := by
  have ha : IntBudget (positionLaw F) (incidence b (ballKernel b.side R 1))
      (b.N * ballExpense b.density R) := h.coulomb_ball hl hd hF hr (by linarith)
  have hb : IntBudget (positionLaw F) (incidence b (annKernel b.side (R/4) R))
      (b.N * rimExpense b.density R) :=
    h.coulomb_annulus hl hd hF (by positivity) (by linarith) (by linarith)
  have hc := (h.spill_control hl hd hF hr hs.le).scale (by norm_num : (0:ℝ) ≤ 4)
  have ht := h.tail_incidence hl hd hF hr (by linarith)
  refine (((((ha.add hb).add hc).add ht).scale (by norm_num : (0:ℝ) ≤ 4)).weaken
    (le_of_eq (by unfold shortExpense; ring))).mono
    (Finset.measurable_fun_sum _ fun i _ ↦ (shortRow_meas _ _ i).pow_const 2)
    (fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
  intro X
  simp only [incidence,spillPower,shortPower,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [shortRow,add_div,add_div,add_div,mul_div_assoc]
  refine (four_squares _ _ _ _).trans_eq ?_
  ring

end CoulombBEC
