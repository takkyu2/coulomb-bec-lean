module

public import CoulombBEC.Average

/-!
# First and second occupation moments of the projected paired state
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

namespace Band

variable {N : ℕ} {B : Band} {p r : Wave}

def mean (B : Band) (p : Wave) := B.z p ^ 2 / (1 - B.z p ^ 2)
def anomalous (B : Band) (p : Wave) := B.z p / (1 - B.z p ^ 2)
def addPair (B : Band) (p : Wave) (x : Config N) := B.z p * (countMode p x + 1)

theorem denom (B : Band) (p : Wave) : 0 < 1 - B.z p ^ 2 := by
  nlinarith [B.nonneg p, B.small p]

theorem mean_nonneg (B : Band) (p : Wave) : 0 ≤ B.mean p :=
  div_nonneg (sq_nonneg _) (B.denom p).le

theorem anomalous_nonneg (B : Band) (p : Wave) : 0 ≤ B.anomalous p :=
  div_nonneg (B.nonneg p) (B.denom p).le

theorem addPair_nonneg (B : Band) (p : Wave) (x : Config N) : 0 ≤ B.addPair p x :=
  mul_nonneg (B.nonneg p) (by linarith [countMode_nonneg x p])

theorem first (B : Band) (N : ℕ) (hp : p ≠ 0) :
    occupation (B.trial N) p ≤ B.mean p * mass (B.trial N) := by
  have h := B.recurrence N hp (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun _ _ _ _ _ _ ↦ rfl)
  simp only [mul_one, avg_add, avg_n, avg_one] at h
  rw [mean, div_mul_eq_mul_div, le_div_iff₀ (B.denom p)]
  linarith

theorem second (B : Band) (N : ℕ) (hp : p ≠ 0) :
    B.avg (fun x : Config N ↦ (countMode p x) ^ 2) ≤
      B.avg (fun x : Config N ↦ (B.addPair p x) ^ 2) ∧
    B.avg (fun x : Config N ↦ (B.addPair p x) ^ 2) ≤
      2 * B.anomalous p ^ 2 * mass (B.trial N) := by
  have h := B.recurrence N hp (countMode p) (fun x ↦ countMode p x + 1)
    (fun x ↦ by linarith [countMode_nonneg x p])
    (fun _ _ _ hij hi hj ↦ count_creation_same hij hi hj hp)
  have he : B.avg (fun x : Config N ↦ B.addPair p x ^ 2) =
      B.z p ^ 2 * (B.avg (fun x : Config N ↦ countMode p x ^ 2)
        + 2 * occupation (B.trial N) p + mass (B.trial N)) := by
    simp only [addPair, mul_pow, add_sq, one_pow, mul_one, avg_add, avg_scale, avg_n, avg_one]
  have hm : B.avg (fun x : Config N ↦ countMode p x ^ 2) ≤
      B.avg (fun x : Config N ↦ B.addPair p x ^ 2) := by
    simp only [addPair, mul_pow, avg_scale]
    simpa only [sq] using h
  refine ⟨hm, ?_⟩
  have ha := B.first N hp
  rw [mean, div_mul_eq_mul_div, le_div_iff₀ (B.denom p)] at ha
  have hb := mul_le_mul_of_nonneg_left hm (sq_nonneg (B.z p))
  have hc : B.avg (fun x : Config N ↦ B.addPair p x ^ 2) * (1 - B.z p ^ 2) ≤
      B.z p ^ 2 * (2 * occupation (B.trial N) p + mass (B.trial N)) := by
    linarith only [hb, he]
  rw [anomalous, div_pow, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ (sq_pos_of_pos (B.denom p))]
  have hd := mul_le_mul_of_nonneg_right hc (B.denom p).le
  have hf := mul_le_mul_of_nonneg_left ha (sq_nonneg (B.z p))
  have hg := mul_nonneg (sq_nonneg (B.z p))
    (mul_pos (B.denom p) (B.mass_pos N)).le
  linarith only [hd, hf, hg]

end Band

end CoulombBEC
