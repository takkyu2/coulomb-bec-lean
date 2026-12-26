module

public import CoulombBEC.Two

/-!
# Weighted sums for the canonical paired trial vector
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

namespace Band

variable {N : ℕ} {B : Band} {f g : Config N → ℝ} {p r : Wave}

def avg (B : Band) (f : Config N → ℝ) := ∑' x, f x * B.coeff x ^ 2

theorem avg_sum (B : Band) (f : Config N → ℝ) :
    HasSum (fun x ↦ f x * B.coeff x ^ 2) (B.avg f) :=
  (B.series _ (fun _ h ↦ by simp [h])).hasSum

theorem avg_congr (h : ∀ x, B.Active x → f x = g x) : B.avg f = B.avg g := by
  refine tsum_congr fun x ↦ ?_
  by_cases hx : B.coeff x = 0
  · simp [hx]
  rw [h x (active_of_ne hx)]

theorem avg_le (h : ∀ x, B.Active x → f x ≤ g x) : B.avg f ≤ B.avg g := by
  refine (B.avg_sum f).summable.tsum_le_tsum ?_ (B.avg_sum g).summable
  intro x
  by_cases hx : B.coeff x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (h x (active_of_ne hx)) (sq_nonneg _)

theorem avg_const (c : ℝ) : B.avg (fun _ : Config N ↦ c) = c * mass (B.trial N) :=
  by simp only [avg, tsum_mul_left, mass, trial]

@[simp] theorem avg_one : B.avg (fun _ : Config N ↦ 1) = mass (B.trial N) := by
  rw [avg_const, one_mul]

theorem avg_scale (c : ℝ) (f : Config N → ℝ) :
    B.avg (fun x ↦ c * f x) = c * B.avg f := by
  simp only [avg, mul_assoc, tsum_mul_left]

theorem avg_add (f g : Config N → ℝ) :
    B.avg (fun x ↦ f x + g x) = B.avg f + B.avg g := by
  simp only [avg, add_mul, (B.avg_sum f).summable.tsum_add (B.avg_sum g).summable]

theorem avg_sub (f g : Config N → ℝ) :
    B.avg (fun x ↦ f x - g x) = B.avg f - B.avg g := by
  simp only [avg, sub_mul, (B.avg_sum f).summable.tsum_sub (B.avg_sum g).summable]

theorem avg_n (B : Band) (N : ℕ) (p : Wave) :
    B.avg (fun x : Config N ↦ countMode p x) = occupation (B.trial N) p := rfl

theorem avg_prod (B : Band) (N : ℕ) {p r : Wave} (hp : p ≠ r) :
    two p r (fun (_ _ : Fin N) x ↦ B.coeff x ^ 2) =
      B.avg (fun x : Config N ↦ countMode p x * countMode r x) := by
  rw [two_eval _ _ (f := fun x : Config N ↦ B.coeff x ^ 2) (B.domain N 1).1]
  simp only [avg, pairCount_ne hp]

/-- An exact inequality on a projected geometric variable. At the upper
boundary the missing transitions have the favorable sign. -/
theorem recurrence (B : Band) (N : ℕ) (hp : p ≠ 0) (f g : Config N → ℝ)
    (hg : ∀ x, 0 ≤ g x)
    (hf : ∀ i j x, i ≠ j → x i = 0 → x j = 0 → f (x + transfer i j p) = g x) :
    B.avg (fun x ↦ countMode p x * f x) ≤
      (B.z p) ^ 2 * B.avg (fun x ↦ (countMode p x + 1) * g x) := by
  let a (x : Config N) := f x * B.coeff x ^ 2 / countMode p x
  let c (x : Config N) := B.z p ^ 2 * ((countMode p x + 1) * g x) * B.coeff x ^ 2 / holes x
  have ha : Summable a := B.series _ fun _ h ↦ by simp [a,h]
  have hc : Summable c := B.series _ fun _ h ↦ by simp [c,h]
  have he : B.avg (fun x ↦ countMode p x * f x) = two p (-p) (fun _ _ ↦ a) := by
    rw [two_eval _ _ ha]
    refine tsum_congr fun x ↦ ?_
    rw [pairCount_ne (wave_ne_neg hp)]
    by_cases hx : B.coeff x = 0
    · simp [a, hx]
    rw [← (active_of_ne hx).1 p]
    by_cases hm : countMode p x = 0
    · simp [hm]
    unfold a
    field_simp
  have ht := two_shift (0 : Wave) 0 p (fun _ _ ↦ a)
  simp only [zero_add, zero_sub] at ht
  have hb : two 0 0 (fun i j x ↦ a (x + transfer i j p)) = two 0 0 (fun _ _ ↦ c) := by
    refine two_congr fun i j x hij hi hj ↦ ?_
    unfold a c
    rw [hf i j x hij hi hj, count_creation_same hij hi hj hp]
    have hz := congrArg (fun t : ℝ ↦ t ^ 2) (B.ratio hij hi hj hp)
    simp only [mul_pow, neg_sq, Real.sq_sqrt (holes_nonneg x)] at hz
    have hh := holes_pos hij hi hj
    have hn : 0 < countMode p x + 1 := by linarith [countMode_nonneg x p]
    field_simp
    linear_combination g x * hz
  rw [he, ht, hb, two_eval _ _ hc, ← avg_scale]
  have hg' := B.avg_sum (fun x ↦ (B.z p) ^ 2 * ((countMode p x + 1) * g x))
  have hw : Summable (fun x ↦ pairCount 0 0 x * c x) :=
    B.series _ fun _ h ↦ by simp [c,h]
  refine hw.tsum_le_tsum ?_ hg'.summable
  intro x
  rw [pairCount_zero]
  unfold c
  by_cases hm : holes x = 0
  · rw [hm, zero_mul]
    have := hg x
    have := countMode_nonneg x p
    positivity
  rw [mul_div_cancel₀ _ hm]

end Band

end CoulombBEC
