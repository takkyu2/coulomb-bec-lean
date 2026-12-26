module

public import CoulombBEC.SamplingGram

/-!
# A deterministic lower bound on kernel coverage after removing the diagonal
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L ε : ℝ}

theorem sampling_coverage (hL : 0 < L) (z : Fin N → Site) (w : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ 1) :
    (∑ i, w i)^2 ≤ ∑ i, sampleRow L univ z i * w i := by
  let a := fun i ↦ (w i : ℂ)
  have hs := sampling_gram hL univ z a
  have hu := hs.summable.le_tsum (0:Wave)
    (fun p _ ↦ mul_nonneg (cloudW_pos hL p).le (sq_nonneg _))
  have ht := hu.trans (hs.tsum_eq.trans_le (gram_upper hL univ z a))
  have he : sampleFourier univ z a 0 = ↑(∑ i, w i) := by
    simp [sampleFourier,a,Complex.ofReal_sum]
  rw [cloudW_zero hL,he,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at ht
  refine ht.trans (sum_le_sum fun i _ ↦ ?_)
  rw [show a i = _ from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hw i) (hb i)) (sampleRow_nn hL _ _ _)

def attenuate (ε N r : ℝ) := 1 / (1 + ε * r / N)

theorem attenuation {n r : ℝ} (hn : 0 < n) (he : 0 < ε) (hr : 0 ≤ r) :
    0 < attenuate ε n r ∧ attenuate ε n r ≤ 1 ∧
      n * attenuate ε n r = n - ε * (r * attenuate ε n r) := by
  unfold attenuate
  have hh : 0 < 1 + ε*r/n := by positivity
  refine ⟨by positivity,div_le_one_of_le₀ (by simpa using div_nonneg (mul_nonneg he.le hr) hn.le)
    hh.le,?_⟩
  field_simp
  ring

theorem total_coverage (hL : 0 < L) (hn : 0 < (N:ℝ)) (he : 0 < ε) (z : Fin N → Site) :
    (1 - 2*ε) * (N:ℝ)^2 ≤ ∑ i, sampleRow L univ z i *
      attenuate ε N (sampleRow L univ z i) := by
  let w (i) := attenuate ε N (sampleRow L univ z i)
  let M := ∑ i, sampleRow L univ z i * w i
  have hh i := attenuation hn he (sampleRow_nn hL univ z i)
  have hw := sampling_coverage hL z w (fun i ↦ (hh i).1.le) (fun i ↦ (hh i).2.1)
  change (∑ i, w i)^2 ≤ M at hw
  have hs : (N:ℝ) * (∑ i, w i) = (N:ℝ)^2 - ε * M := by
    unfold M
    rw [mul_sum,mul_sum,show (N:ℝ)^2 = ∑ _ : Fin N, (N:ℝ) by simp [sq],← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ (hh i).2.2
  have h : (N:ℝ)^2 ≤ M + 2*ε*M := by
    nlinarith [sq_nonneg ((∑ i, w i) - (N:ℝ))]
  change _ ≤ M
  rcases le_total M ((N:ℝ)^2) with hm | hm
  · nlinarith
  · exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (by linarith)) hm

def siteWeight (L ε : ℝ) (z : Fin N → Site) (i j : Fin N) :=
  sampler L (z i - z j) * attenuate ε N (sampleRow L (univ.erase i) z j)

theorem offdiag_coverage (hL : 0 < L) (hn : 0 < (N:ℝ)) (he : 0 < ε) (z : Fin N → Site) :
    (1 - 2*ε) * (N:ℝ)^2 - N * sampler L 0 ≤
    ∑ i, ∑ j ∈ univ.erase i, siteWeight L ε z i j := by
  let A (i j : Fin N) := sampler L (z j - z i) * attenuate ε N (sampleRow L univ z j)
  have hm : (1-2*ε) * (N:ℝ)^2 ≤ ∑ i, ∑ j, A i j := by
    rw [sum_comm]
    simpa only [sampleRow,A,sum_mul] using total_coverage hL hn he z
  rw [sub_le_iff_le_add]
  refine hm.trans ?_
  rw [show (N:ℝ) * sampler L 0 = ∑ _ : Fin N, sampler L 0 by simp,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_erase_add _ _ (mem_univ i)]
  refine add_le_add (sum_le_sum fun j _ ↦ ?_) ?_
  · unfold A siteWeight
    rw [← sampler_symm hL (z j - z i),neg_sub]
    apply mul_le_mul_of_nonneg_left _ (sampler_nn hL _)
    have hu := sampleRow_nn hL (univ.erase i) z j
    refine one_div_le_one_div_of_le (by positivity) ?_
    have ha : sampleRow L (univ.erase i) z j ≤ sampleRow L univ z j :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ ↦ sampler_nn hL _)
    gcongr
  · unfold A
    rw [sub_self]
    exact mul_le_of_le_one_right (sampler_nn hL _)
      (attenuation hn he (sampleRow_nn hL _ _ _)).2.1

end CoulombBEC
