module

public import CoulombBEC.ClipError
public import CoulombBEC.VelocityKernel

/-!
# Clipped complex velocity fitted to the conditional many-body drift
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

def velo (b : Box) (z : ℂ) := Complex.I * (((b.N:ℝ)⁻¹:ℝ):ℂ) * z
def light (b : Box) (t : Finset Wave) (c : Wave → ℝ) (δ : ℝ) : Vec b :=
  fun i X ↦ clip δ (velo b (fieldValue t c i X))

theorem velo_norm (b : Box) (z : ℂ) : ‖velo b z‖ = ‖z‖ / b.N := by
  rw [velo,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (b.N:ℝ)⁻¹),mul_comm,div_eq_mul_inv]

variable {P δ : ℝ} {t : Finset Wave} {c : Wave → ℝ}

theorem light_control (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ p ∈ t, c p^2 ≤ green b.side p) (hδ : 0 < δ) :
    Control b (light b t c δ) δ (4 * diagonalBound P) where
  cont i := (clip_cont hδ).comp (continuous_const.mul (fieldValue_cont t c i))
  flat i X r := by simp only [light,field_flat]
  size _ _ := clip_size hδ _
  second i j hij X r := by
    apply (clip_dist hδ _ _).trans
    have hh := (norm_sub_le (kernelValue t c i j (X+place j r)) (kernelValue t c i j X)).trans
      (add_le_add (kernel_bound ht hP hz hc i j _) (kernel_bound ht hP hz hc i j _))
    rw [show ∀ x y, velo b x - velo b y = velo b (x-y) from fun x y ↦ (mul_sub ..).symm,
      velo_norm,one_change t c i j hij]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh b.num_pos.le)
      zero_le_two).trans_eq (by rw [Box.density,div_div_eq_mul_div]; ring)

theorem control_scale {p : Vec b} {C : ℝ} (hp : Control b p δ C) {x : ℝ} (hx : 0 ≤ x) :
    Control b ((x:ℂ) • p) (x*δ) (x*C) where
  cont i := continuous_const.mul (hp.cont i)
  flat i X r := by simp only [Pi.smul_apply,hp.flat]
  size i X := by
    simp only [Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_left (hp.size i X) hx
  second i j hij X r := by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hx,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hp.second i j hij X r) hx

end Walk

end CoulombBEC
