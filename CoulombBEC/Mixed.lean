module

public import CoulombBEC.Geometric

/-!
# Mixed occupation and pair moments without independence after projection
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

namespace Band

variable {N : ℕ} {B : Band} {p r : Wave}

theorem avg_finite (B : Band) (f : Config N → ℝ) :
    B.avg f = ∑ x ∈ (B.finite N).toFinset, f x * B.coeff x ^ 2 := by
  refine tsum_eq_sum fun x hx ↦ ?_
  have h : B.coeff x = 0 := by simpa [Function.mem_support, trial] using hx
  simp [h]

theorem mixed (B : Band) (f g : Config N → ℝ)
    (hf : B.avg (fun x ↦ f x ^ 2) ≤ 2 * B.anomalous p ^ 2 * mass (B.trial N))
    (hg : B.avg (fun x ↦ g x ^ 2) ≤ 2 * B.anomalous r ^ 2 * mass (B.trial N)) :
    B.avg (fun x ↦ f x * g x) ≤ 2 * B.anomalous p * B.anomalous r * mass (B.trial N) := by
  have hs : B.avg (fun x ↦ f x * g x) ^ 2 ≤
      B.avg (fun x ↦ f x ^ 2) * B.avg (fun x ↦ g x ^ 2) := by
    rw [avg_finite, avg_finite, avg_finite]
    convert sum_mul_sq_le_sq_mul_sq (B.finite N).toFinset
      (fun x ↦ f x * B.coeff x) (fun x ↦ g x * B.coeff x) using 1
    · congr 1
      refine sum_congr rfl fun x _ ↦ ?_
      ring
    simp only [mul_pow]
  have hh := B.mass_pos N
  have ha := B.anomalous_nonneg p
  have hb := B.anomalous_nonneg r
  have h1 : 0 ≤ B.avg (fun x ↦ g x ^ 2) :=
    tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  refine hs.trans ((mul_le_mul hf hg h1 (by positivity)).trans_eq ?_)
  ring

theorem mixed_count (B : Band) (N : ℕ) (hp : p ≠ 0) (hr : r ≠ 0) :
    B.avg (fun x : Config N ↦ countMode p x * countMode r x) ≤
      2 * B.anomalous p * B.anomalous r * mass (B.trial N) := by
  have ha := B.second N hp
  have hb := B.second N hr
  exact B.mixed _ _ (ha.1.trans ha.2) (hb.1.trans hb.2)

theorem mixed_add (B : Band) (N : ℕ) (hp : p ≠ 0) (hr : r ≠ 0) :
    B.avg (fun x : Config N ↦ B.addPair p x * B.addPair r x) ≤
      2 * B.anomalous p * B.anomalous r * mass (B.trial N) :=
  B.mixed _ _ (B.second N hp).2 (B.second N hr).2

end Band

end CoulombBEC
