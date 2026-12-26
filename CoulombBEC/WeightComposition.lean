module

public import CoulombBEC.WeightScales
public import CoulombBEC.ProfileControl

/-!
# Composition with smooth compact profiles, with no dependence on the number of labels
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ M : ℝ} {f : ℝ → ℝ} {U : Torus N → ℝ}

theorem BoxSmooth.compose (hu : BoxSmooth ℓ U) (hf : ContDiff ℝ ∞ f) :
    BoxSmooth ℓ (f ∘ U) := hf.comp hu

theorem CoreRegular.d_comp (hf : CoreRegular f) (hu : BoxSmooth ℓ U) (hl : 0 < ℓ) (a : Axis N) :
    axisD ℓ a (f ∘ U) = (deriv f ∘ U) * axisD ℓ a U := by
  funext X
  have hh := ((hf.diff _).comp (0:ℝ) (hu.slope hl a X)).deriv
  simp only [disp_zero,add_zero] at hh
  exact hh

def profileSup (f : ℝ → ℝ) := sSup (Set.range fun t ↦ ‖f t‖)

theorem CoreRegular.sup (hf : CoreRegular f) (t : ℝ) : ‖f t‖ ≤ profileSup f := by
  obtain ⟨C,hc⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  exact le_csSup ⟨C,Set.forall_mem_range.mpr hc⟩ ⟨t,rfl⟩

def chainCost : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, _ => profileSup f
  | n+1, f, M => profileSup f + 2^n * chainCost n (deriv f) M * (1+M)

theorem chainCost_nn (hf : CoreRegular f) (hm : 0 ≤ M) (n : ℕ) : 0 ≤ chainCost n f M := by
  induction n generalizing f with
  | zero => exact (norm_nonneg _).trans (hf.sup 0)
  | succ n ih =>
    rw [chainCost]
    have := ih hf.next
    exact add_nonneg ((norm_nonneg _).trans (hf.sup 0)) (by positivity)

namespace ScalePoint

variable (x : ScalePoint N)

theorem comp_weights (hf : CoreRegular f) (hu : BoxSmooth x.side U)
    (n : ℕ) (hm : x.size n U ≤ M) :
    x.size n (f ∘ U) ≤ chainCost n f M ∧
    ∀ b, x.mark b n (f ∘ U) ≤ chainCost n f M * x.mark b n U := by
  induction n generalizing f with
  | zero => exact ⟨hf.sup _,fun b ↦ by simp [mark]⟩
  | succ n ih =>
    have hi := ih hf.next ((x.size_step n U).trans hm)
    let C := chainCost n (deriv f) M
    have h₀ := (x.size_nn _ _).trans hm
    have hc : 0 ≤ C := chainCost_nn hf.next h₀ n
    have ht := hu.compose hf.next.smooth
    have hh (a : Axis N) : x.size n (axisD x.side a (f ∘ U)) ≤
        (2^n*C) * x.size n (axisD x.side a U) := by
      rw [hf.d_comp hu x.hl,mul_assoc]
      exact (x.size_mul ht (hu.d a) n).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hi.1 (x.size_nn _ _)) (by positivity))
    have hp := (norm_nonneg _).trans (hf.sup 0)
    have hr : 2^n * C * (1+M) ≤ chainCost (n+1) f M := le_add_of_nonneg_left hp
    have hk : 2^n * C ≤ chainCost (n+1) f M :=
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right h₀)).trans hr
    constructor
    · rw [size]
      refine max_le ((hf.sup _).trans (le_add_of_nonneg_right (show 0 ≤ 2^n * C * (1+M)
        by positivity))) ?_
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ hh a) x.hr.le).trans ?_
      rw [← mul_sum,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left (((x.size_d _ _).trans hm).trans
        (le_add_of_nonneg_left zero_le_one)) (by positivity)).trans hr
    intro b
    rw [mark]
    apply max_le
    · refine (mul_le_mul_of_nonneg_left (hh b) x.hr.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul hk (x.mark_first b n U) (mul_nonneg x.hr.le (x.size_nn _ _))
        ((show 0 ≤ 2^n*C by positivity).trans hk)
    have he (a : Axis N) : x.mark b n (axisD x.side a (f ∘ U)) ≤
        (2^n * C) * (x.mark b (n+1) U * x.size n (axisD x.side a U) +
          x.mark b n (axisD x.side a U)) := by
      rw [hf.d_comp hu x.hl,mul_assoc]
      refine (x.mark_mul ht (hu.d a) b n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [mul_add,← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((hi.2 b).trans (mul_le_mul_of_nonneg_left (x.mark_step b _ _) hc)) (x.size_nn _ _))
        (mul_le_mul_of_nonneg_right hi.1 (x.mark_nn _ _ _))
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ he a) x.hr.le).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hr (x.mark_nn _ _ _)))
    rw [← mul_sum,sum_add_distrib,← mul_sum,mul_left_comm,mul_assoc (2^n*C)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb := x.mark_nn b (n+1) U
    linear_combination x.mark b (n+1) U * (x.size_d n U).trans hm + x.mark_d b n U

end ScalePoint

end CoulombBEC
