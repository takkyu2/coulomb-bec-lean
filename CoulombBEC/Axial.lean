module

public import CoulombBEC.KineticFlux

/-!
# Contraction of one three-dimensional block of the position gradient
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f : Amp N} {D : Axis N → FieldFn N}

def axial (ℓ : ℝ) (p : Wave) (D : Fin 3 → FieldFn N) : FieldFn N :=
  fun X ↦ ∑ a, ((↑(p a) * mesh ℓ : ℝ):ℂ) * D a X

def blockDir (ℓ : ℝ) (p : Wave) (D : Axis N → FieldFn N) (j : Fin N) :=
  axial ℓ p (fun a ↦ D (j,a))

theorem blockDir_real (hd : ∀ i, RealWave (D i) (momentum ℓ i f)) (p : Wave) (j : Fin N) :
    RealWave (blockDir ℓ p D j) (longitudinal ℓ j p f) := by
  have he : longitudinal ℓ j p f =
      ∑ a : Fin 3, ((p a : ℝ)* mesh ℓ) • momentum ℓ (j,a) f := by
    funext x
    simp only [longitudinal_eq,twiceDot,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,momentum,component,mul_assoc]
  rw [he]
  exact RealWave.sum univ fun a _ ↦ (hd (j,a)).scale ((p a:ℝ)*mesh ℓ)

theorem axial_bound {W : Fin 3 → FieldFn N} (hw : ∀ a, MemLp (W a) 2 volume)
    (ℓ : ℝ) (p : Wave) :
    MemLp (axial ℓ p W) 2 volume ∧
      normSq (axial ℓ p W) ≤ energy ℓ p * ∑ a, normSq (W a) := by
  have hi : MemLp (axial ℓ p W) 2 volume :=
    memLp_finsetSum _ fun a _ ↦ (hw a).const_mul _
  refine ⟨hi,?_⟩
  have hh a (_ : a ∈ univ) := normSq_int (hw a)
  unfold normSq
  rw [← integral_finsetSum _ hh,← integral_const_mul]
  refine integral_mono (normSq_int hi) ((integrable_finsetSum _ hh).const_mul _) fun X ↦ ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,energy_components]
  simpa only [sq_abs,abs_mul,mul_pow] using sum_mul_sq_le_sq_mul_sq univ
    (fun a ↦ |(p a:ℝ)*mesh ℓ|) (fun a ↦ ‖W a X‖)

theorem blockDir_bound (hd : ∀ i, MemLp (D i) 2 volume) (ℓ : ℝ) (p : Wave) :
    (∀ j, MemLp (blockDir ℓ p D j) 2 volume) ∧
      ∑ j, normSq (blockDir ℓ p D j) ≤ energy ℓ p * ∑ i, normSq (D i) := by
  rw [Fintype.sum_prod_type, mul_sum]
  have hh (j : Fin N) := axial_bound (fun a ↦ hd (j,a)) ℓ p
  exact ⟨fun j ↦ (hh j).1,sum_le_sum fun j _ ↦ (hh j).2⟩

end CoulombBEC
