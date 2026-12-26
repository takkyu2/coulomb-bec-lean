module

public import CoulombBEC.Model

/-!
# Green coefficients and a uniform row estimate

The square summability of the point Green function is a finite-box fact.
Only the explicitly displayed shell estimates are uniform in the side.
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

theorem rowConstant_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < rowConstant ℓ := by
  have := shellConstant_pos
  unfold rowConstant
  positivity

theorem weight_pos (ℓ : ℝ) (p : Wave) : 0 < weight ℓ p :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _))

theorem weight_le (ℓ : ℝ) (p : Wave) : weight ℓ p ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (energy_nonneg _ _))
    (add_nonneg zero_le_one (energy_nonneg _ _))

@[simp] theorem weight_zero (ℓ : ℝ) : weight ℓ 0 = 1 := by simp [weight]

variable {ℓ K : ℝ}

theorem green_sq_high (hℓ : 0 < ℓ) {u : ℝ} (hu : 0 < u) (s : Finset Wave)
    (hs : ∀ p ∈ s, u ^ 2 ≤ energy ℓ p) :
    ∑ p ∈ s, green ℓ p ^ 2 ≤ ℓ ^ 3 * shellConstant / u := by
  simpa only [green, one_div, inv_pow] using coulomb_high hℓ hu s hs

/-- Fourier-space L² convergence of the periodic, neutralized Green function. -/
theorem green_square (hℓ : 0 < ℓ) :
    Summable (fun p ↦ green ℓ p ^ 2) ∧
    (∑' p, green ℓ p ^ 2) ≤ ℓ ^ 3 * shellConstant / mesh ℓ := by
  have h : ∀ s : Finset Wave, ∑ p ∈ s, green ℓ p ^ 2 ≤ ℓ ^ 3 * shellConstant / mesh ℓ := by
    intro s
    have hs := green_sq_high hℓ (mesh_pos hℓ) (s.erase 0) fun p hp ↦
      pow_le_pow_left₀ (mesh_pos hℓ).le (mesh_le_norm (mesh_pos hℓ) (mem_erase.mp hp).1) 2
    by_cases h0 : (0 : Wave) ∈ s
    · simpa only [sum_erase_eq_sub h0, green_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, sub_zero] using hs
    simpa only [erase_eq_of_notMem h0] using hs
  exact ⟨summable_of_sum_le (fun _ ↦ sq_nonneg _) h,
    Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) h⟩

private theorem weight_sq_le {p : Wave} (hℓ : 0 < ℓ) (hp : p ≠ 0) :
    weight ℓ p ^ 2 ≤ envelope (radius ℓ p) := by
  have hr := radius_pos hℓ hp
  have hpl := plasma_pos (radius ℓ p)
  have hb : plasma (radius ℓ p) ≤ 1 + radius ℓ p ^ 2 := by
    unfold plasma
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    nlinarith [sq_nonneg (radius ℓ p)]
  rw [weight, div_pow, one_pow, envelope]
  apply one_div_le_one_div_of_le (by positivity)
  unfold energy
  rw [sq (1 + _)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hb hpl.le (by positivity)

theorem weight_sq_sum (hℓ : 0 < ℓ) (s : Finset Wave) :
    ∑ p ∈ s, weight ℓ p ^ 2 ≤ 1 + ℓ ^ 3 * shellConstant := by
  have h := uniform_profile hℓ envelope_dom
  rw [div_le_iff₀ (by positivity : 0 < ℓ ^ 3)] at h
  calc
    _ ≤ ∑ p ∈ s, ((if p = 0 then 1 else 0) + envelope (radius ℓ p)) := by
      refine sum_le_sum fun p _ ↦ ?_
      by_cases hp : p = 0
      · simp [hp]
      simpa [hp] using weight_sq_le hℓ hp
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add
      · simp; split <;> norm_num
      · refine ((profile_hasSum hℓ envelope_dom).summable.sum_le_tsum s
          (fun _ _ ↦ envelope_nonneg _)).trans (h.trans ?_)
        unfold shellConstant
        nlinarith [mul_pos (pow_pos hℓ 3) depletionConstant_pos]

/-- x and the sign of the particle transfer may be chosen independently
for each row. A cutoff at K² gives an error of order K⁻¹. -/
theorem green_row (hℓ : 0 < ℓ) (hK : 0 < K) (s : Finset Wave)
    (hs : ∀ q ∈ s, (K ^ 2) ^ 2 ≤ energy ℓ q) {σ : Wave → Wave}
    (hinj : Function.Injective σ) :
    ∑ q ∈ s, green ℓ q * weight ℓ (σ q) ≤ rowConstant ℓ / K := by
  have hg := green_sq_high hℓ (sq_pos_of_pos hK) s hs
  have hw := weight_sq_sum hℓ (s.image σ)
  rw [sum_image hinj.injOn] at hw
  have hg' : K ^ 2 * ∑ q ∈ s, green ℓ q ^ 2 ≤ ℓ ^ 3 * shellConstant := by
    rw [mul_comm, ← le_div_iff₀ (sq_pos_of_pos hK)]
    exact hg
  rw [le_div_iff₀ hK, sum_mul]
  calc
    _ ≤ ∑ q ∈ s, (K ^ 2 * green ℓ q ^ 2 + weight ℓ (σ q) ^ 2) := by
      refine sum_le_sum fun q _ ↦ ?_
      nlinarith [sq_nonneg (K * green ℓ q - weight ℓ (σ q)),
        sq_nonneg (K * green ℓ q), sq_nonneg (weight ℓ (σ q))]
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; unfold rowConstant; linarith

end CoulombBEC
