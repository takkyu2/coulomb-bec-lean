module

public import CoulombBEC.SmoothJets
public import CoulombBEC.MixedIdentity
public import CoulombBEC.PointGraph

/-!
# Dirichlet energy of a smooth trial wave in labelled coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {F G : FieldFn N} {b : Box} {U : Site → ℝ}

def dirDensity (ℓ : ℝ) (F : FieldFn N) (X : Torus N) :=
  ∑ a, ‖axisD ℓ a F X‖^2

theorem BoxSmooth.dir_cont (h : BoxSmooth ℓ F) (hl : 0 < ℓ) :
    Continuous (dirDensity ℓ F) := continuous_finsetSum _ fun a _ ↦ ((h.d a).cont hl).norm.pow _

theorem BoxSmooth.axis_diff (h : BoxSmooth ℓ F) (hl : 0 < ℓ) (a : Axis N) :
    Derivative (axisLine ℓ a) F (pD ℓ a F) := by
  simpa only [Pi.zero_apply,mul_zero,mul_one,zero_add] using
    (h.jet hl a).product (Derivative.const (axisLine ℓ a) 1)

theorem cont_int {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] [CompactSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {𝕂 : Type*} [NormedAddCommGroup 𝕂] {v : α → 𝕂}
    (hv : Continuous v) : Integrable v μ :=
  hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem BoxSmooth.kin_sum (h : BoxSmooth ℓ F) (hl : 0 < ℓ) :
    HasSum (fun x ↦ free ℓ x * ‖fc F x‖^2) (∫ X, dirDensity ℓ F X) := by
  have hh (a : Axis N) (_ : a ∈ univ) :
      HasSum (fun x ↦ component ℓ x a ^ 2 * ‖fc F x‖^2) (∫ X, ‖axisD ℓ a F X‖^2) := by
    have ht := h.axis_diff hl a
    have hm := fourier_mass ht.2.lim
    simp only [ht.axis_fc,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hm
    simpa only [normSq,pD,Pi.smul_apply,norm_smul,norm_neg,Complex.norm_I,one_mul] using hm
  simp only [dirDensity,free_components,sum_mul]
  rw [integral_finsetSum _ (fun a _ ↦ cont_int (show Continuous
    (fun X ↦ ‖axisD ℓ a F X‖^2) from ((h.d a).cont hl).norm.pow 2))]
  exact hasSum_sum hh

theorem BoxSmooth.form_domain (h : BoxSmooth ℓ F) (hl : 0 < ℓ) : FiniteEnergy ℓ F :=
  ⟨(h.cont hl).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    (h.kin_sum hl).summable⟩

theorem BoxSmooth.kin_eq (h : BoxSmooth ℓ F) (hl : 0 < ℓ) :
    positionKinetic ℓ F = ∫ X, dirDensity ℓ F X := (h.kin_sum hl).tsum_eq

end CoulombBEC
