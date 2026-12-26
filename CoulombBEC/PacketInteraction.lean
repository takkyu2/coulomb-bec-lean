module

public import CoulombBEC.Smearing

/-!
# Only pairs meeting the selected particle pay the smearing error
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ t : ℝ} {s : Finset (Config N)} {f : Amp N}

def measuredInteraction (s : Finset (Config N)) (ℓ t : ℝ) (k : Fin N) (f : Amp N) :=
  (∑ i, ∑ j, if i = j then 0 else pairMatrix s (smearing ℓ t i j k) i j f f) / (4 * N : ℝ)

theorem OnCore.interaction_sum (hf : OnCore s f) (hℓ : 0 < ℓ) (ht : 0 < t) (k : Fin N) :
    HasSum (fun c ↦ interaction (green ℓ) (CoulombBEC.measured ℓ t k f c) (CoulombBEC.measured ℓ t k f c))
      (partitionZ ℓ t * measuredInteraction s ℓ t k f) := by
  have hh (i j : Fin N) : HasSum (fun c ↦ if i = j then 0 else
        pairMatrix s (green ℓ) i j (CoulombBEC.measured ℓ t k f c) (CoulombBEC.measured ℓ t k f c))
      (partitionZ ℓ t * if i = j then 0 else pairMatrix s (smearing ℓ t i j k) i j f f) := by
    by_cases hij : i = j
    · simp [hij]
    · simpa only [ite_eq_right hij] using measured_pair hℓ ht hij k s f
  simp only [fun c ↦ core_interaction (hf.measured ℓ t k c) (hf.measured ℓ t k c) (green ℓ),
    measuredInteraction, ← mul_div_assoc,mul_sum]
  exact (hasSum_sum (s := univ) (fun i _ ↦ hasSum_sum (s := univ) (fun j _ ↦ hh i j))).div_const _

theorem affected_sum (k : Fin N) :
    ∑ i, ∑ j, twiceAffected i j k = 2 * (N : ℝ) := by
  simp [twiceAffected,sum_add_distrib,two_mul]

theorem OnCore.measured_le (hf : OnCore s f) (hℓ : 0 < ℓ) (ht : 0 ≤ t) (k : Fin N) :
    measuredInteraction s ℓ t k f ≤ interaction (green ℓ) f f + t * mass f / 2 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  rw [measuredInteraction,core_interaction hf hf]
  have he : t * mass f / 2 = (∑ i, ∑ j, twiceAffected i j k * (t * mass f)) / (4 * N : ℝ) := by
    simp only [← sum_mul,affected_sum]
    field_simp; ring
  rw [he,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  have hm := mul_nonneg ht (mass_nonneg f)
  by_cases hij : i = j
  · simp only [ite_eq_left hij,zero_add]
    exact mul_nonneg (by unfold twiceAffected; split_ifs <;> norm_num) hm
  simp only [ite_eq_right hij]
  have hh := hf.pair_smear hij hℓ ht
  by_cases he' : i = k ∨ j = k
  · have ha : 1 ≤ twiceAffected i j k := by
      unfold twiceAffected
      split_ifs <;> first | (norm_num; done) | tauto
    rw [show smearing ℓ t i j k = smoothGreen ℓ t by ext; simp only [smearing,ite_eq_left he']]
    exact hh.trans (add_le_add le_rfl (le_mul_of_one_le_left hm ha))
  · rw [show smearing ℓ t i j k = green ℓ by ext; simp only [smearing,ite_eq_right he']]
    exact le_add_of_nonneg_right (mul_nonneg (by unfold twiceAffected; split_ifs <;> norm_num) hm)

end CoulombBEC
