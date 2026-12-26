module

public import CoulombBEC.PairEstimate

/-!
# Cancellation between exchange and the condensate pair terms
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

namespace Band

variable {N : ℕ} {B : Band} {p q : Wave}

def total (B : Band) := ∑ p ∈ B.modes, B.mean p

theorem total_nonneg (B : Band) : 0 ≤ B.total :=
  sum_nonneg fun _ _ ↦ B.mean_nonneg _

theorem mean_off (B : Band) (hp : p ∉ B.modes) : B.mean p = 0 := by
  simp [mean,B.off p hp]

theorem anomalous_off (B : Band) (hp : p ∉ B.modes) : B.anomalous p = 0 := by
  simp [anomalous,B.off p hp]

theorem outside_off (B : Band) (N : ℕ) (hp : p ∉ B.modes) :
    outside (B.trial N) p = 0 := by
  by_cases h : p = 0
  · simp [h]
  have hh := B.first N h
  rw [B.mean_off hp, zero_mul] at hh
  simp only [outside, ite_eq_right h, le_antisymm hh (occupation_nonneg _ _)]

theorem outside_total (B : Band) (N : ℕ) :
    N * mass (B.trial N) - occupation (B.trial N) 0 ≤ B.total * mass (B.trial N) := by
  rw [← ((B.domain N 1).outside_number).tsum_eq, tsum_eq_sum (s := B.modes)
    (fun _ h ↦ B.outside_off N h), total, sum_mul]
  refine sum_le_sum fun p hp ↦ ?_
  rw [outside, ite_eq_right (B.nonzero p hp)]
  exact B.first N (B.nonzero p hp)

theorem mean_le_total (B : Band) (q : Wave) : B.mean q ≤ B.total := by
  by_cases hq : q ∈ B.modes
  · exact single_le_sum (f := B.mean) (fun _ _ ↦ B.mean_nonneg _) hq
  rw [B.mean_off hq]
  exact B.total_nonneg

theorem base_point (B : Band) (x : Config N) (q : Wave) :
    countMode 0 x * countMode q x - B.addPair q x * √(holes x) ≤
    N * (1 - B.z q) * countMode q x - N * B.z q +
    B.z q * ((N - countMode 0 x) + countMode q x + 1) := by
  have hh := mul_le_mul_of_nonneg_left (holes_lower x) (B.addPair_nonneg q x)
  have hm := mul_nonneg (sub_nonneg.mpr (countMode_le x 0))
    (mul_nonneg (sub_nonneg.mpr (B.small q).le) (countMode_nonneg x q))
  unfold addPair at *
  linarith only [hm, hh]

theorem base_upper (B : Band) (N : ℕ) (hq : q ≠ 0) :
    B.base N q ≤ ((N : ℝ) * ((1 - B.z q) * B.mean q - B.z q) +
      B.z q * (2 * B.total + 1)) * mass (B.trial N) := by
  have hh := avg_le (B := B) (fun (x : Config N) _ ↦ B.base_point x q)
  simp only [avg_add, avg_sub, avg_scale, avg_n, avg_one, avg_const] at hh
  have ho := B.outside_total N
  have ha := B.first N hq
  have hm := ha.trans (mul_le_mul_of_nonneg_right (B.mean_le_total q) (B.mass_pos N).le)
  have h1 := mul_le_mul_of_nonneg_left ha (mul_nonneg (Nat.cast_nonneg N)
    (sub_nonneg.mpr (B.small q).le))
  have h2 := mul_le_mul_of_nonneg_left (add_le_add ho hm) (B.nonneg q)
  rw [base, avg_sub]
  linarith only [h1, h2, hh]

end Band

end CoulombBEC
