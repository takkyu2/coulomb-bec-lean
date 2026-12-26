module

public import CoulombBEC.Mixed

/-!
# Pair creation, annihilation and exchange channels of the trial state
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

namespace Band

variable {N : ℕ} {B : Band} {p r q : Wave} {i j : Fin N} {x : Config N}

def channel (B : Band) (N : ℕ) (p r q : Wave) : ℝ :=
  two p r (fun (i j : Fin N) x ↦ B.coeff x * B.coeff (x + transfer i j q))

def twin (B : Band) (N : ℕ) (p r : Wave) :=
  two 0 0 (fun (i j : Fin N) x ↦
    B.coeff (x + transfer i j p) * B.coeff (x + transfer i j r))

theorem channel_exchange (B : Band) (N : ℕ) (p : Wave) (hq : q ≠ 0) :
    B.channel N p (p + q) q =
      B.avg (fun x : Config N ↦ countMode p x * countMode (p+q) x) := by
  rw [← B.avg_prod N (show p ≠ p + q by simpa using hq), channel]
  refine two_congr fun i j x hij hi hj ↦ ?_
  have hs : B.coeff (x + transfer i j q) = B.coeff x := by
    apply B.coeff_congr
    intro k
    have h := transfer_change x hij q k
    rw [hi, hj, add_sub_cancel_right] at h
    linarith
  rw [hs, sq]

theorem channel_twin (B : Band) (N : ℕ) (p q : Wave) :
    B.channel N p (-p) q = B.twin N p (p+q) := by
  have he := two_shift (0 : Wave) 0 p
    (fun (i j : Fin N) x ↦ B.coeff x * B.coeff (x + transfer i j q))
  rw [zero_add, zero_sub] at he
  rw [channel, he, twin]
  refine two_congr fun i j x _ _ _ ↦ ?_
  rw [show x + transfer i j p + transfer i j q = x + transfer i j (p+q) by
    simp only [transfer, kick_add]; abel]

theorem twin_symm (B : Band) (N : ℕ) (p r : Wave) :
    B.twin N p r = B.twin N r p :=
  two_congr fun _ _ _ _ _ _ ↦ mul_comm _ _

theorem twin_create (B : Band) (N : ℕ) (hp : p ≠ 0) :
    B.twin N 0 p = B.avg (fun x : Config N ↦ - (B.addPair p x * √(holes x))) := by
  let f (x : Config N) := -(B.addPair p x) * B.coeff x ^ 2 / √(holes x)
  have hf : Summable f := B.series _ fun _ h ↦ by simp [f,h]
  have he : B.twin N 0 p = two 0 0 (fun _ _ ↦ f) := by
    refine two_congr fun i j x hij hi hj ↦ ?_
    rw [transfer_zero, add_zero]
    unfold f addPair
    rw [eq_div_iff (sqrt_pos_of_pos (holes_pos hij hi hj)).ne', mul_assoc,
      B.ratio hij hi hj hp]
    ring
  rw [he, two_eval _ _ hf]
  refine tsum_congr fun x ↦ ?_
  rw [pairCount_zero]
  unfold f
  by_cases hz : holes x = 0
  · simp [hz]
  have hh := (holes_nonneg x).lt_of_ne (Ne.symm hz)
  rw [← mul_div_assoc, div_eq_iff (sqrt_pos_of_pos hh).ne']
  linear_combination B.addPair p x * B.coeff x ^ 2 * Real.sq_sqrt hh.le

theorem twin_pair (B : Band) (N : ℕ) (hp : p ≠ 0) (hr : r ≠ 0) :
    B.twin N p r ≤ B.avg (fun x : Config N ↦ B.addPair p x * B.addPair r x) := by
  let f (x : Config N) := B.addPair p x * B.addPair r x * B.coeff x ^ 2 / holes x
  have hf : Summable f := B.series _ fun _ h ↦ by simp [f,h]
  have he : B.twin N p r = two 0 0 (fun _ _ ↦ f) := by
    refine two_congr fun i j x hij hi hj ↦ ?_
    unfold f addPair
    rw [eq_div_iff (holes_pos hij hi hj).ne']
    have he := congrArg₂ (· * ·) (B.ratio hij hi hj hp) (B.ratio hij hi hj hr)
    rw [mul_mul_mul_comm, ← sq, sq_sqrt (holes_nonneg x)] at he
    rw [he]
    ring
  rw [he, two_eval _ _ hf]
  have hg : Summable (fun x ↦ pairCount 0 0 x * f x) :=
    B.series _ fun _ h ↦ by simp [f,h]
  refine hg.tsum_le_tsum ?_ (B.avg_sum _).summable
  intro x
  rw [pairCount_zero]
  unfold f
  by_cases hz : holes x = 0
  · rw [hz, zero_mul]
    exact mul_nonneg (mul_nonneg (B.addPair_nonneg p x) (B.addPair_nonneg r x)) (sq_nonneg _)
  rw [mul_div_cancel₀ _ hz]

end Band

end CoulombBEC
