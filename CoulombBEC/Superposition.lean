module

public import CoulombBEC.FieldGram
public import CoulombBEC.Tagged

/-!
# A Fourier trace estimate for vector-valued form-domain data at the spectral bottom
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {N : ℕ} {ℓ E : ℝ} {s : Finset (Config N)} {v : Fin N → Amp N}

theorem synth_core (hv : ∀ i, OnCore s (v i)) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, HasSum (fun p ↦ shortHeat ℓ 1 p * mass (synth v p)) C ∧
    C ≤ (∑ i, charge s ℓ i (v i)) + (∑' p, shortHeat ℓ 1 p) * ∑ i, mass (v i) := by
  let M (i j : Fin N) := if i = j then 0 else pairMatrix s (shortHeat ℓ 1) i j (v i) (v j)
  let A (i j : Fin N) := if i = j then 0 else pairMatrix s (shortHeat ℓ 1) i j (v i) (v i)
  let D (i j : Fin N) := if i = j then (∑' p, shortHeat ℓ 1 p) * mass (v i) else 0
  have hh (i j : Fin N) : HasSum (fun p ↦ shortHeat ℓ 1 p * corr (v i) (v j) (transfer i j p))
      (M i j + D i j) := by
    by_cases hij : i = j
    · subst j
      simpa [M,D,corr_self_zero] using (short_sum hℓ).hasSum.mul_right (mass (v i))
    simpa only [M,D,ite_eq_right hij,add_zero] using pair_matrix_sum (hv i) (hv j) hij (shortHeat ℓ 1)
  have hu (i j : Fin N) : 2 * M i j ≤ A i j + A j i := by
    by_cases h : i = j
    · simp [h,M,A]
    simpa only [M,A,ite_eq_right h,ite_eq_right (Ne.symm h)] using pair_short_cross hℓ (hv j) h (v i)
  have he := hasSum_sum (s := univ) fun i _ ↦ hasSum_sum (s := univ) fun j _ ↦ hh i j
  have hd : ∑ i, ∑ j, D i j = (∑' p, shortHeat ℓ 1 p) * ∑ i, mass (v i) := by simp [D,mul_sum]
  have hb := sum_le_sum (s := univ) fun i _ ↦ sum_le_sum (s := univ) fun j _ ↦ hu i j
  simp only [← mul_sum,sum_add_distrib] at hb
  rw [sum_comm (f := fun i j ↦ A j i)] at hb
  refine ⟨∑ i, ∑ j, (M i j + D i j),?_,?_⟩
  · simp only [synth_square (fun i ↦ (hv i).domain ℓ),mul_sum]
    exact he
  · simp only [sum_add_distrib,hd]
    refine add_le_add ?_ le_rfl
    change (∑ i, ∑ j, M i j) ≤ ∑ i, ∑ j, A i j
    linarith only [hb]

theorem fieldConstant_pos : 0 < fieldConstant := by
  have := shellConstant_pos
  unfold fieldConstant packetCost
  positivity

theorem short_volume (b : Box) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) :
    (∑' p, shortHeat b.side 1 p) ≤ 4 * b.N * (1 + shellConstant) := by
  have hn : b.volume ≤ b.N := by
    rw [b.number]
    exact le_mul_of_one_le_left b.vol_pos.le hd
  have hm : 1 ≤ (b.N:ℝ) := (b.one_le_volume hl).trans hn
  refine (short_upper b.side_pos).trans ?_
  rw [mul_assoc,mul_add (b.N:ℝ),mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add hm
    (mul_le_mul_of_nonneg_right hn shellConstant_pos.le)) (by norm_num)

theorem Bottom.synth_core_bound (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    {s : Finset (Config b.N)} {v : Fin b.N → Amp b.N} (hv : ∀ i, OnCore s (v i))
    (t : Finset Wave) :
    (∑ p ∈ t, profileW b.side p * mass (synth v p)) ≤ 16 * b.N *
      ∑ i, (shiftForm b.side E (v i) (v i) + fieldConstant * mass (v i)) := by
  obtain ⟨C,hc,hu⟩ := synth_core hv b.side_pos
  have hs := (hc.summable.sum_le_tsum t fun p _ ↦ mul_nonneg
    ((div_nonneg (profileW_pos _ _).le (by norm_num : (0:ℝ) ≤ 4)).trans
      (shortHeat_comp b.side_pos p).1) (mass_nonneg _)).trans_eq hc.tsum_eq
  calc
    _ ≤ 4 * C := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
      rw [mul_sum]
      refine sum_le_sum fun p _ ↦ ?_
      rw [← mul_assoc,mul_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp
        (shortHeat_comp b.side_pos p).1) (mass_nonneg _)
    _ ≤ _ := by
      refine le_trans (mul_le_mul_of_nonneg_left (hu.trans (add_le_add
        (sum_le_sum (fun i _ ↦ h.charge_core hl (hv i) i))
        (mul_le_mul_of_nonneg_right (short_volume b hl hd)
          (sum_nonneg fun i _ ↦ mass_nonneg _)))) (by norm_num : (0:ℝ) ≤ 4)) ?_
      rw [mul_sum,← sum_add_distrib,mul_sum,mul_sum]
      exact sum_le_sum fun i _ ↦ le_of_eq (by unfold fieldConstant; ring)

end CoulombBEC
