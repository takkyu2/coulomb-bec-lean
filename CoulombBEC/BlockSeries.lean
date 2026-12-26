module

public import CoulombBEC.BlockFrequency

/-!
# Summable coverage of the full nonnegative frequency axis by dyadic scales
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {w e C A : ℝ}

theorem cover (hw : 0 ≤ w) (he : 0 < e) : ∃ n : ℕ, Within e (2^n) w := by
  have hh : 1 ≤ (w+e)/e := (one_le_div he).mpr (le_add_of_nonneg_left hw)
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hh (by norm_num : 1 < (2:ℝ)^6)
  rw [pow_right_comm,le_div_iff₀ he] at hl
  rw [pow_right_comm,pow_succ' (2:ℝ) n,div_lt_iff₀ he] at hu
  refine ⟨n,by rwa [mul_comm],?_⟩
  rw [mul_comm e]
  exact (le_add_of_nonneg_right he.le).trans hu.le

theorem block_series {ι : Type*} {freq F : ι → ℝ} (he : 0 < e)
    (hw : ∀ i, 0 ≤ freq i) (hf : HasSum F A) (hC : 0 ≤ C)
    (hh : ∀ (s : Finset ι) (κ : ℝ), 1 ≤ κ → (∀ i ∈ s, Within e κ (freq i)) →
      ∑ i ∈ s, F i ≤ C/κ^2) : A ≤ 2*C := by
  classical
  choose m hm using fun i ↦ cover (hw i) he
  refine le_of_tendsto' (show Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, F i) atTop (𝓝 A) from hf)
    (fun s ↦ ?_)
  rw [← sum_fiberwise_of_maps_to (g:=m) (t:=s.image m)
    (fun i hi ↦ mem_image_of_mem m hi) F]
  have hg := (hasSum_geometric_two.mul_right C)
  refine le_trans (b := ∑ n ∈ s.image m, (1/2:ℝ)^n*C) ?_
    ((hg.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans_eq hg.tsum_eq)
  refine sum_le_sum fun n _ ↦ (hh _ (2^n) (one_le_pow₀ (by norm_num))
    (fun i hi ↦ ?_)).trans ?_
  · rw [← (mem_filter.mp hi).2]
    exact hm i
  rw [div_pow,one_pow,one_div,inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hC (by positivity)
    (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

end Zoom

end CoulombBEC
