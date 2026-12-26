module

public import CoulombBEC.SamplingKernel

/-!
# Gram matrix identity and a weighted sampling inequality with no separation hypothesis
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type*} {L : ℝ} {s : Finset ι} {z : ι → Site}

def sampleRow (L : ℝ) (s : Finset ι) (z : ι → Site) (i : ι) :=
  ∑ j ∈ s, sampler L (z i - z j)

theorem sampler_self (hL : 0 < L) : 1 ≤ sampler L 0 := by
  have hh := RCLike.hasSum_re ℂ (sampler_char hL 0)
  simp only [wave_at_zero,mul_one] at hh
  change HasSum (cloudW L) (sampler L 0) at hh
  have ht := hh.summable.le_tsum (0:Wave)
    (fun p _ ↦ show 0 ≤ cloudW L p from (cloudW_pos hL p).le)
  exact (cloudW_zero hL).symm.trans_le (ht.trans_eq hh.tsum_eq)

theorem sampleRow_nn (hL : 0 < L) (s : Finset ι) (z : ι → Site) (i : ι) :
    0 ≤ sampleRow L s z i := sum_nonneg fun _ _ ↦ sampler_nn hL _

theorem sampleRow_pos (hL : 0 < L) {i : ι} (hi : i ∈ s) (z : ι → Site) :
    0 < sampleRow L s z i := by
  exact (zero_lt_one.trans_le (sampler_self hL)).trans_le
    ((show sampler L 0 = sampler L (z i - z i) by rw [sub_self]).trans_le
      (single_le_sum (f := fun j ↦ sampler L (z i - z j)) (fun _ _ ↦ sampler_nn hL _) hi))

def sampleFourier (s : Finset ι) (z : ι → Site) (a : ι → ℂ) (p : Wave) : ℂ :=
  ∑ i ∈ s, conj (a i) * waveFn p (z i)

def gramForm (L : ℝ) (s : Finset ι) (z : ι → Site) (a : ι → ℂ) :=
  ∑ i ∈ s, ∑ j ∈ s, sampler L (z i - z j) * (conj (a i) * a j).re

theorem sampling_gram (hL : 0 < L) (s : Finset ι) (z : ι → Site) (a : ι → ℂ) :
    HasSum (fun p ↦ cloudW L p * ‖sampleFourier s z a p‖ ^ 2) (gramForm L s z a) := by
  have hh (i j : ι) := RCLike.hasSum_re ℂ ((sampler_char hL (z i - z j)).mul_right
    (conj (a i) * a j))
  have he := hasSum_sum (s := s) fun i _ ↦ hasSum_sum (s := s) fun j _ ↦ hh i j
  have hm (p : Wave) :
      ‖sampleFourier s z a p‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s,
        (waveFn p (z i - z j) * (conj (a i) * a j)).re := by
    have hx := congrArg Complex.re (Complex.mul_conj' (sampleFourier s z a p))
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at hx
    rw [← hx]
    simp only [sampleFourier,map_sum,sum_mul_sum,Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [wave_difference,map_mul,starRingEnd_apply,star_star]
    congr 1
    ring
  have hi (u : ℝ) (a : ℂ) : RCLike.re ((u:ℂ) * a) = u * a.re := by simp
  simp only [mul_assoc,hi] at he
  simpa only [gramForm,hm,mul_sum,mul_assoc] using he

theorem gram_upper (hL : 0 < L) (s : Finset ι) (z : ι → Site) (a : ι → ℂ) :
    gramForm L s z a ≤ ∑ i ∈ s, sampleRow L s z i * ‖a i‖ ^ 2 := by
  let M (i j : ι) := sampler L (z i - z j) * ‖a i‖^2
  have he : (∑ i ∈ s, ∑ j ∈ s, M i j) = ∑ i ∈ s, sampleRow L s z i * ‖a i‖ ^ 2 := by
    simp only [sampleRow,M,sum_mul]
  have hu (i j) : 2 * (sampler L (z i - z j) * (conj (a i) * a j).re) ≤ M i j + M j i := by
    have ht := Complex.re_le_norm (conj (a i) * a j)
    rw [norm_mul,Complex.norm_conj] at ht
    unfold M
    rw [show sampler L (z j - z i) = sampler L (z i - z j) by
      rw [← sampler_symm hL,neg_sub], ← mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖a i‖ - ‖a j‖)]) (sampler_nn hL _)
  have hh := sum_le_sum (s := s) fun i _ ↦ sum_le_sum (s := s) fun j _ ↦ hu i j
  simp only [← mul_sum,sum_add_distrib] at hh
  rw [sum_comm (f := fun i j ↦ M j i),he] at hh
  unfold gramForm
  linarith

end CoulombBEC
