module

public import CoulombBEC.UniformQuadrature
public import CoulombBEC.OrbitalRows

/-!
# Quadrature tests centered at the exact orbital averages
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant

def sampleWeight (ℓ R : ℝ) (x _y z : Site) := smearKernel ℓ R (x-z)
def sampleDiff (ℓ R : ℝ) (w : Bool) (x y z : Site) :=
  smearKernel ℓ R (x-z) *
    (rowCloud ℓ w (y-z) - siteConv (rowCloud ℓ w) (cloudPDF ℓ R) (y-x))

theorem smear_even (ℓ R : ℝ) (x : Site) : smearKernel ℓ R (-x) = smearKernel ℓ R x := by
  simp [smearKernel]

theorem sampleWeight_cont (hr : 0 < R) (ℓ : ℝ) :
    Continuous (fun p : (Site × Site) × Site ↦ sampleWeight ℓ R p.1.1 p.1.2 p.2) :=
  (smear_cont hr ℓ).comp ((continuous_fst.fst).sub continuous_snd)

theorem sampleDiff_cont (hs : 1 < ℓ/2) (hr : 0 < R) (w : Bool) :
    Continuous (fun p : (Site × Site) × Site ↦ sampleDiff ℓ R w p.1.1 p.1.2 p.2) := by
  have hc := rowCloud_cont hs w
  have ht := siteConv_cont (cont_int hc) (cloudPDF_cont hr ℓ)
  exact (sampleWeight_cont hr ℓ).mul
    ((hc.comp (continuous_fst.snd.sub continuous_snd)).sub
      (ht.comp (continuous_fst.snd.sub continuous_fst.fst)))

theorem sampleWeight_int (hl : 0 < ℓ) (hr : 0 < R) (hR : R < ℓ/2) (x y : Site) :
    ℓ^3 * (∫ z, sampleWeight ℓ R x y z) = 1 := by
  simp only [sampleWeight,integral_sub_left_eq_self,smear_total hl hr hR]
  field_simp

theorem sampleDiff_int (hs : 1 < ℓ/2) (hr : 0 < R) (hR : R < ℓ/2) (w : Bool) (x y : Site) :
    ℓ^3 * (∫ z, sampleDiff ℓ R w x y z) = 0 := by
  have hl : 0 < ℓ := by linarith
  let V := siteConv (rowCloud ℓ w) (cloudPDF ℓ R) (y-x)
  have he (z) : ℓ^3 * sampleDiff ℓ R w x y z =
      rowCloud ℓ w (y-z) * cloudPDF ℓ R (z-x) - V * cloudPDF ℓ R (z-x) := by
    unfold sampleDiff V
    rw [← cloudPDF_even ℓ R (z-x),neg_sub,cloudPDF]
    ring
  have hv : Continuous (fun z ↦ cloudPDF ℓ R (z-x)) :=
    (cloudPDF_cont hr ℓ).comp (continuous_id.sub continuous_const)
  have hu : Continuous (fun z ↦ rowCloud ℓ w (y-z)) :=
    (rowCloud_cont hs w).comp (continuous_const.sub continuous_id)
  rw [← integral_const_mul]
  simp only [he]
  have ha : Integrable (fun z ↦ rowCloud ℓ w (y-z) * cloudPDF ℓ R (z-x)) volume :=
    cont_int (hu.mul hv)
  rw [integral_sub ha ((cont_int hv).const_mul V),
    sample_translate,integral_const_mul,integral_sub_right_eq_self,
    cloudPDF_total hl hr hR,mul_one]
  exact sub_self V

end CoulombBEC
