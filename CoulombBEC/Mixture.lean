module

public import CoulombBEC.SmoothSelection
public import CoulombBEC.PlacementFloor

/-!
# Variational bounds can be averaged with configuration-dependent probabilities
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}
variable {ι : Type} [Fintype ι] {A : ι → Torus N → ℝ}
variable {t : ℝ} {H : ι → Torus N → ℝ}

theorem TestFloor.offset (h : TestFloor ℓ (E-t) W) (hl : 0 < ℓ) :
    TestFloor ℓ E (fun X ↦ t + W X) := by
  refine ⟨(integrable_const t).add h.1,fun F hf ↦ ?_⟩
  have hi : Integrable (fun X ↦ ‖F X‖^2) volume := cont_int ((hf.cont hl).norm.pow 2)
  have hv := int_times_cont h.1 (show Continuous (fun X ↦ ‖F X‖^2) from (hf.cont hl).norm.pow 2)
  simp only [expect,add_mul,integral_add (hi.const_mul _) hv,integral_const_mul]
  have hh := h.2 _ hf
  unfold normSq expect at hh
  unfold normSq
  linarith only [hh]

def blend (A : ι → Torus N → ℝ) (H : ι → Torus N → ℝ) (X : Torus N) :=
  ∑ r, H r X * A r X ^ 2

theorem SmoothChoice.blend_int (ha : SmoothChoice ℓ A) (hl : 0 < ℓ)
    (hh : ∀ r, Integrable (H r) volume) : Integrable (blend A H) volume :=
  integrable_finsetSum _ fun r _ ↦ int_times_cont (hh r) (((ha.smooth r).cont hl).pow 2)

theorem SmoothChoice.mix (ha : SmoothChoice ℓ A) (hl : 0 < ℓ)
    (hh : ∀ r, TestFloor ℓ E (H r)) :
    TestFloor ℓ E (fun X ↦ selectionCost ℓ A X + blend A H X) := by
  have hI := ha.blend_int hl (fun r ↦ (hh r).1)
  refine ⟨(cont_int (ha.cost_cont hl)).add hI,fun F hf ↦ ?_⟩
  let B (r) := complexifyField (A r) * F
  have hb (r) : BoxSmooth ℓ (B r) := (ha.smooth r).cplx.mul hf
  have hi (r) : Integrable (fun X ↦ ‖B r X‖^2) volume :=
    cont_int (((hb r).cont hl).norm.pow 2)
  have ht : (∑ r, normSq (B r)) = normSq F := by
    unfold normSq
    rw [← integral_finsetSum _ (fun r _ ↦ hi r)]
    exact integral_congr_ae (ae_of_all _ fun X ↦ by
      simp only [B,complexifyField,Pi.mul_apply,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,← sum_mul,ha.total,one_mul])
  have hn : Continuous (fun X ↦ ‖F X‖^2) := (hf.cont hl).norm.pow 2
  have hj := int_times_cont (cont_int (μ:=volume) (ha.cost_cont hl)) hn
  have hk := int_times_cont hI hn
  have hd : (∑ r, ∫ X, dirDensity ℓ (B r) X) =
      (∫ X, dirDensity ℓ F X) + expect F (selectionCost ℓ A) := by
    rw [← integral_finsetSum _ (fun r _ ↦ cont_int ((hb r).dir_cont hl)),
      expect,← integral_add (cont_int (hf.dir_cont hl)) hj]
    exact integral_congr_ae (ae_of_all _ fun X ↦ ha.partition hl hf X)
  have he : (∑ r, expect (B r) (H r)) = expect F (blend A H) := by
    unfold expect
    rw [← integral_finsetSum _ (fun r _ ↦ int_times_cont (hh r).1
      (show Continuous (fun X ↦ ‖B r X‖^2) from ((hb r).cont hl).norm.pow 2))]
    simp only [blend,B,complexifyField,Pi.mul_apply,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sum_mul,mul_assoc]
  have hx := sum_le_sum (s:=univ) fun r _ ↦ (hh r).2 _ (hb r)
  rw [← mul_sum,ht,sum_add_distrib,hd,he,add_assoc] at hx
  simp only [expect,add_mul,integral_add hj hk]
  exact hx

end CoulombBEC
