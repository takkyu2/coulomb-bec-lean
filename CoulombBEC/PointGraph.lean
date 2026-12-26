module

public import CoulombBEC.PositionOperator
public import CoulombBEC.SiteSeries
public import CoulombBEC.ShortSource

/-!
# The mean-zero, point-charge eigen-equation in physical coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {R E : ℝ} {ψ : Amp b.N} {F L : FieldFn b.N}

def longKernel (ℓ R : ℝ) (z : Site) :=
  (siteSeries (fun q ↦ longSymbol ℓ R q / ℓ^3) z).re

def greenKernel (ℓ R : ℝ) (z : Site) := centeredCore ℓ R z + longKernel ℓ R z

theorem longKernel_series {ℓ : ℝ} (hl : 0 < ℓ) (hr : 0 < R) :
    (fun z ↦ (longKernel ℓ R z:ℂ)) = siteSeries (fun q ↦ longSymbol ℓ R q / ℓ^3) :=
  funext fun z ↦ siteSeries_real ((longSymbol_sum hl hr).div_const _) (by simp) z

theorem long_kernel (b : Box) (hr : 0 < R) :
    SiteKernel b (longKernel b.side R) (longSymbol b.side R) := by
  have ht := (longSymbol_sum b.side_pos hr).div_const (b.side^3)
  constructor
  · rw [longKernel_series b.side_pos hr]
    exact (siteSeries_cont ht).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro q
    rw [longKernel_series b.side_pos hr,siteSeries_coeff ht]
    rfl
  refine ⟨tailCost R 0,fun q ↦ ?_⟩
  rw [longSymbol,abs_mul,abs_of_nonneg (green_nonneg _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (smoothFactor_le hr _ _) (green_nonneg _ _)

theorem short_kernel (hr : 0 < R) (hs : R < b.side/2) :
    SiteKernel b (centeredCore b.side R) (shortCoefficient b.side R) := by
  refine ⟨centeredCore_L2 b.side_pos hr hs,?_,⟨1+tailCost R 0,?_⟩⟩
  · intro q
    rw [shortCoefficient_eq b.side_pos hr hs,siteCoeff,centeredCore_wave b.side_pos hr hs]
    rfl
  intro q
  rw [shortCoefficient_eq b.side_pos hr hs,abs_mul,abs_of_nonneg (green_nonneg _ _),mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (green_nonneg _ _)
  simpa only [abs_one] using (abs_sub 1 (smoothFactor b.side R q)).trans
    (add_le_add le_rfl (smoothFactor_le hr _ _))

theorem siteCoeff_add {U V : Site → ℂ} (hu : MemLp U 2 volume) (hv : MemLp V 2 volume)
    (q : Wave) : siteCoeff (fun z ↦ U z + V z) q = siteCoeff U q + siteCoeff V q := by
  have hm : MemLp (waveFn (-q)) 2 volume :=
    (waveFn (-q)).continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [siteCoeff,mul_add]
  exact integral_add (hm.integrable_mul hu) (hm.integrable_mul hv)

theorem green_kernel (hr : 0 < R) (hs : R < b.side/2) :
    SiteKernel b (greenKernel b.side R) (green b.side) := by
  have ha := short_kernel hr hs
  have hb := long_kernel b hr
  constructor
  · simp only [greenKernel,Complex.ofReal_add]
    exact ha.lp.add hb.lp
  · intro q
    simp only [greenKernel,Complex.ofReal_add,siteCoeff_add ha.lp hb.lp,
      ha.symbol,hb.symbol,shortCoefficient_eq b.side_pos hr hs,longSymbol]
    push_cast
    ring
  exact ⟨1,by simp [abs_of_nonneg (green_nonneg _ _)]⟩

theorem Eigen.point_equation (h : Eigen b E ψ) (hr : 0 < R) (hs : R < b.side/2)
    (ha : RealWave F ψ) (hl : RealWave L (lap b.side ψ)) :
    ∀ᵐ X, L X + (pairPotential b (greenKernel b.side R) X:ℂ) * F X = (E:ℂ) * F X :=
  h.position_equation (green_kernel hr hs) ha hl

end CoulombBEC
