module

public import CoulombBEC.SamplingGram

/-!
# Trace bound for evaluating a trigonometric polynomial at an arbitrary point cloud
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ComplexConjugate
variable {ι : Type*} {L : ℝ}

def wavePoly (t : Finset Wave) (u : Wave → ℂ) (x : Site) :=
  ∑ p ∈ t, u p * waveFn p x

theorem sample_dual (hL : 0 < L) (s : Finset ι) (z : ι → Site) (a : ι → ℂ)
    (t : Finset Wave) (u : Wave → ℂ) :
    2 * ∑ i ∈ s, (conj (a i) * wavePoly t u (z i)).re ≤
    (∑ i ∈ s, sampleRow L s z i * ‖a i‖ ^ 2) + ∑ p ∈ t, ‖u p‖ ^ 2 / cloudW L p := by
  have hs := sampling_gram hL s z a
  have hu := (hs.summable.sum_le_tsum t (fun p _ ↦
    mul_nonneg (cloudW_pos hL p).le (sq_nonneg _))).trans (hs.tsum_eq.trans_le
      (gram_upper hL s z a))
  refine le_trans ?_ (add_le_add hu le_rfl)
  have he : (∑ i ∈ s, conj (a i) * wavePoly t u (z i)) =
      ∑ p ∈ t, u p * sampleFourier s z a p := by
    simp only [wavePoly,sampleFourier,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ by ring
  rw [← Complex.re_sum,he,Complex.re_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have hb := Complex.re_le_norm (u p * sampleFourier s z a p)
  rw [norm_mul] at hb
  refine le_trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)) ?_
  have := cloudW_pos hL p
  rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ this]
  nlinarith [sq_nonneg (cloudW L p * ‖sampleFourier s z a p‖ - ‖u p‖)]

theorem sampling_bound (hL : 0 < L) (s : Finset ι) (z : ι → Site)
    (t : Finset Wave) (u : Wave → ℂ) :
    ∑ i ∈ s, ‖wavePoly t u (z i)‖ ^ 2 / sampleRow L s z i ≤
      ∑ p ∈ t, ‖u p‖ ^ 2 / cloudW L p := by
  let a (i : ι) := wavePoly t u (z i) / (sampleRow L s z i : ℂ)
  have he (i) (_hi : i ∈ s) :
      (conj (a i) * wavePoly t u (z i)).re =
      ‖wavePoly t u (z i)‖ ^ 2 / sampleRow L s z i := by
    rw [show a i = _ from rfl,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      Complex.conj_mul',← Complex.ofReal_pow, ← Complex.ofReal_div,Complex.ofReal_re]
  have hn (i) (hi : i ∈ s) : sampleRow L s z i * ‖a i‖ ^ 2 =
      ‖wavePoly t u (z i)‖ ^ 2 / sampleRow L s z i := by
    have hh := sampleRow_pos hL hi z
    rw [show a i = _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    field_simp
  have hh := sample_dual hL s z a t u
  rw [sum_congr rfl he,sum_congr rfl hn] at hh
  linarith

end CoulombBEC
