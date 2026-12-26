module

public import CoulombBEC.InstalledLabel
public import CoulombBEC.JetPartition

/-!
# A finite randomized choice with the full Dirichlet cost of its selection probabilities
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}
variable {ι : Type} [Fintype ι] {A : ι → Torus N → ℝ}

def realDir (ℓ : ℝ) (f : Torus N → ℝ) (X : Torus N) :=
  ∑ a, axisD ℓ a f X ^ 2

def selectionCost (ℓ : ℝ) (A : ι → Torus N → ℝ) (X : Torus N) :=
  ∑ r, realDir ℓ (A r) X

structure SmoothChoice (ℓ : ℝ) (A : ι → Torus N → ℝ) : Prop where
  smooth : ∀ r, BoxSmooth ℓ (A r)
  total : ∀ X, ∑ r, A r X ^ 2 = 1

theorem BoxSmooth.real_cont {v : Torus N → ℝ} (h : BoxSmooth ℓ v) (hl : 0 < ℓ) :
    Continuous (realDir ℓ v) :=
  continuous_finsetSum _ fun a _ ↦ ((h.d a).cont hl).pow _

namespace SmoothChoice
variable (h : SmoothChoice ℓ A)
include h

theorem cost_cont (hl : 0 < ℓ) : Continuous (selectionCost ℓ A) :=
  continuous_finsetSum _ fun r _ ↦ (h.smooth r).real_cont hl

theorem tangent (hl : 0 < ℓ) (a : Axis N) (X : Torus N) :
    ∑ r, A r X * axisD ℓ a (A r) X = 0 := by
  have hu : ∑ r, A r * A r = fun _ ↦ 1 := by
    funext Y
    simpa only [Finset.sum_apply,Pi.mul_apply,sq] using h.total Y
  have hd := congrFun (congrArg (axisD ℓ a) hu) X
  rw [BoxSmooth.d_sum (fun r _ ↦ (h.smooth r).mul (h.smooth r)) hl] at hd
  simp only [Finset.sum_apply,fun r ↦ (h.smooth r).d_mul (h.smooth r) hl,
    Pi.add_apply,Pi.mul_apply,axisD_const,Pi.zero_apply,
    fun r ↦ mul_comm (axisD ℓ a (A r) X) (A r X),sum_add_distrib] at hd
  linarith only [hd]

theorem partition (hl : 0 < ℓ) (hf : BoxSmooth ℓ F) (X : Torus N) :
    ∑ r, dirDensity ℓ (complexifyField (A r) * F) X =
      dirDensity ℓ F X + selectionCost ℓ A X * ‖F X‖^2 := by
  simp only [dirDensity,selectionCost,realDir,sum_mul]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun r a ↦
    axisD ℓ a (A r) X ^ 2 * ‖F X‖^2),← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  have hh := partition_coordinate (w:=fun _ : ι ↦ 1) (v:=fun r ↦ (A r X:ℂ))
    (b:=fun r ↦ ((axisD ℓ a (A r) X:ℝ):ℂ)) (s:=univ)
    (by simp [Real.norm_eq_abs,h.total])
    (by simp [← Complex.ofReal_mul,← Complex.ofReal_sum,h.tangent hl a X])
    (axisD ℓ a F X) (F X)
  simp only [one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,sum_mul] at hh
  simp only [fun r ↦ (h.smooth r).cplx.d_mul hf hl,fun r ↦ (h.smooth r).d_cplx hl,
    Pi.add_apply,Pi.mul_apply,complexifyField]
  simpa only [add_comm] using hh

end SmoothChoice

end CoulombBEC
