module

public import CoulombBEC.Cubic

/-!
# No lower momentum cutoff in the empirical-field coefficients
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ P : ℝ} {t : Finset Wave} {c : Wave → ℝ} {p q : Wave}

theorem cubic_diag (ℓ : ℝ) (c : Wave → ℝ) {f : Amp N} (hf : mass f = 1) (q : Wave) :
    cubicEntry ℓ c f q q = (N:ℝ)^2 * (c q ^ 2 * targetS ℓ q) := by
  have hd : densityMode 0 f = (N:ℝ) • f := by
    ext x
    simp [densityMode]
  rw [cubicEntry,sub_self,hd,mass_scale,hf,twiceDot_self,twiceDot_zero,targetS]
  ring

theorem coefficient_energy (ℓ : ℝ) (q : Wave) {v : ℝ} (h : v^2 ≤ green ℓ q) :
    v^2 * energy ℓ q ≤ 1 := by
  rcases (energy_nonneg ℓ q).eq_or_lt with hz | hp
  · rw [← hz,mul_zero]
    exact zero_le_one
  exact (le_div_iff₀ hp).mp h

theorem coefficient_product (ℓ : ℝ) (q p r : Wave) {c d : ℝ}
    (hc : c^2 ≤ green ℓ q) (hd : d^2 ≤ green ℓ p) :
    (c / peak ℓ q * d * (twiceDot ℓ q r / 2))^2 ≤ green ℓ p * energy ℓ r := by
  have hq := peak_pos ℓ q
  have h₁ : (c / peak ℓ q)^2 * energy ℓ q ≤ 1 := by
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
    exact (coefficient_energy ℓ q hc).trans (one_le_pow₀ (one_le_plasma _))
  have h₂ : (twiceDot ℓ q r / 2)^2 ≤ energy ℓ q * energy ℓ r := by
    rw [div_pow]
    linarith only [twiceDot_bound ℓ q r]
  rw [mul_pow,mul_pow]
  have hr := energy_nonneg ℓ r
  refine (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
  calc
    _ = ((c/peak ℓ q)^2*energy ℓ q) * (d^2 * energy ℓ r) := by ring
    _ ≤ 1 * (green ℓ p * energy ℓ r) :=
      mul_le_mul h₁ (mul_le_mul_of_nonneg_right hd hr) (by positivity) zero_le_one
    _ = _ := one_mul _

theorem cubic_first (ℓ : ℝ) {q p : Wave} {c d : ℝ}
    (hc : c^2 ≤ green ℓ q) (hd : d^2 ≤ green ℓ p) :
    |c / peak ℓ q * d * (twiceDot ℓ q p / 2)| ≤ 1 := by
  have he : green ℓ p * energy ℓ p ≤ 1 := by
    rcases (energy_nonneg ℓ p).eq_or_lt with hz | hp
    · rw [← hz,mul_zero]
      exact zero_le_one
    rw [green,div_mul_cancel₀ _ hp.ne']
  have hb := (coefficient_product ℓ q p p hc hd).trans he
  exact abs_le.mpr (by constructor <;> nlinarith only [hb])

theorem cubic_second (hl : 0 < ℓ) (ht : underRadius ℓ P t)
    (hq : q ∈ t) (hp : p ∈ t) (hp' : p ≠ 0) {a b : ℝ}
    (ha : a^2 ≤ green ℓ q) (hb : b^2 ≤ green ℓ p) :
    |a / peak ℓ q * b * (twiceDot ℓ q (q-p) / 2)| ≤ 2*P^2 * green ℓ p := by
  have hw := energy_pos hl hp'
  have hh := coefficient_product ℓ q p (q-p) ha hb
  have hm : energy ℓ (q-p) ≤ 4 * (P^2)^2 * green ℓ p := by
    rw [green,mul_one_div,le_div_iff₀ hw]
    exact (mul_le_mul (ht.diff hp hq) (ht p hp) hw.le (by positivity)).trans_eq (by ring)
  apply le_of_sq_le_sq _ (by have := green_nonneg ℓ p; positivity)
  rw [sq_abs]
  exact hh.trans ((mul_le_mul_of_nonneg_left hm (green_nonneg _ _)).trans_eq (by ring))

theorem cubic_offdiag (hl : 0 < ℓ) (ht : underRadius ℓ P t)
    (hc : ∀ q ∈ t, c q ^ 2 ≤ green ℓ q)
    (f : Amp N) (hq : q ∈ t) (hp : p ∈ t) (hp' : p ≠ 0) (hne : p ≠ q) :
    |cubicEntry ℓ c f q p| ≤
    4 * P^2 * (green ℓ (q-p) * mass (densityMode (q-p) f)) +
    2 * P^2 * (green ℓ p * mass (densityMode p f)) := by
  have hw := energy_pos hl (sub_ne_zero.mpr hne.symm)
  have hx : 1 ≤ 4 * P^2 * green ℓ (q-p) := by
    rw [green,mul_one_div,one_le_div hw]
    exact ht.diff hp hq
  rw [cubicEntry,mul_add,← mul_assoc,← mul_assoc _ (twiceDot ℓ q (q-p) / 2),
    ← mul_assoc (4*P^2),← mul_assoc (2*P^2)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (mass_nonneg _)]
    exact mul_le_mul_of_nonneg_right ((cubic_first ℓ (hc q hq) (hc p hp)).trans hx)
      (mass_nonneg _)
  · rw [abs_mul,abs_of_nonneg (mass_nonneg _)]
    exact mul_le_mul_of_nonneg_right (cubic_second hl ht hq hp hp' (hc q hq) (hc p hp))
      (mass_nonneg _)

end CoulombBEC
