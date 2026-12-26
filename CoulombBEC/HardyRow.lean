module

public import CoulombBEC.HardyCross

/-!
# Removing the drift regularization at the level of a single row
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ}

def softRow (ℓ R ε : ℝ) (i : Fin N) (X : Torus N) :=
  ∑ j ∈ univ.erase i, regularWeight R ε (siteRadius ℓ (relativeSite i j X))

theorem softRow_nn (ℓ R : ℝ) (hε : 0 < ε) (i : Fin N) (X : Torus N) :
    0 ≤ softRow ℓ R ε i X :=
  sum_nonneg fun _ _ ↦ regularWeight_nn _ hε _

theorem softRow_meas (ℓ R ε : ℝ) (i : Fin N) : Measurable (softRow ℓ R ε i) := by
  have hm : Measurable (regularWeight R ε) :=
    (show Measurable (fun r : ℝ ↦ (r^2+ε)⁻¹) by fun_prop).indicator measurableSet_Ioc
  exact Finset.measurable_fun_sum _ fun j _ ↦ hm.comp ((siteRadius_cont ℓ).measurable.comp
    ((continuous_site i).sub (continuous_site j)).measurable)

theorem incident_meas {g : Site → ℝ} (hg : Measurable g) (i : Fin N) : Measurable (incident g i) :=
  Finset.measurable_fun_sum _ fun j _ ↦
    hg.comp ((continuous_site i).sub (continuous_site j)).measurable

theorem ballKernel_meas (ℓ R : ℝ) (k : ℕ) : Measurable (ballKernel ℓ R k) :=
  ((show Measurable (fun r : ℝ ↦ r^k/r^2) by fun_prop).indicator measurableSet_Ioc).comp
    (siteRadius_cont ℓ).measurable

theorem softRow_limit (ℓ R : ℝ) (i : Fin N) (X : Torus N) :
    Tendsto (fun n : ℕ ↦ softRow ℓ R (1/((n:ℝ)+1)) i X) atTop
      (𝓝 (incident (ballKernel ℓ R 0) i X)) := by
  unfold softRow incident ballKernel regularWeight ballPower
  apply tendsto_finsetSum
  intro j _
  by_cases hr : siteRadius ℓ (relativeSite i j X) ∈ Set.Ioc 0 R
  · simp only [Set.indicator_of_mem hr,pow_zero,one_div]
    have ht : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      by simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0))
    simpa using (tendsto_const_nhds.add ht).inv₀
      (show siteRadius ℓ (relativeSite i j X)^2 + 0 ≠ 0 by
        rw [add_zero]; exact pow_ne_zero _ hr.1.ne')
  simp [hr]

theorem softRow_le (hl : 0 < ℓ) (hr : 0 < R) (hε : 0 < ε) (i : Fin N) (X : Torus N) :
    softRow ℓ R ε i X ≤
      (∑ a, (2*hardyDiagonal ℓ R ε i a X - hardyField ℓ R ε i a X ^ 2)) +
        12/R^2 + 13 * crossed (ballKernel ℓ R 1) i X := by
  have hh := diagonal_off_le (univ.erase i) hr hε (fun j ↦ liftPair ℓ i j X)
  have hv := vector_off_le (univ.erase i) hr hε (fun j ↦ liftPair ℓ i j X)
  unfold softRow hardyDiagonal hardyField crossed ballKernel
  rw [sum_sub_distrib,← mul_sum]
  simp only [liftPair,lift_norm hl] at hh hv ⊢
  linarith only [hh,hv,show 12/R^2 = 2*(6/R^2) by ring]

end CoulombBEC
