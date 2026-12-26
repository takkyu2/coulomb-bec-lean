module

public import CoulombBEC.Oscillator
public import CoulombBEC.Squeezing

/-!
# Modewise uncertainty from two squares, without division by the structure factor
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p : Wave}

theorem two_squares {t e A B X C M : ℝ} (ht : 0 < t) (he : t < e)
    (hs : e ^ 2 = 1 + t ^ 2) (hc : A - B = C)
    (ha : ∀ a : ℝ, 4 * a * A ≤ 4 * a ^ 2 * (X+C) + M)
    (hb : ∀ a : ℝ, 4 * a * B ≤ 4 * a ^ 2 * X + M) :
    2 * t * (e - t) * C ≤ 4 * t ^ 2 * X + M := by
  let a := t * (e-t)
  let d := t * (e+t)
  have ha' : 0 < a := mul_pos ht (sub_pos.mpr he)
  have hd : 0 < d := mul_pos ht (add_pos (ht.trans he) ht)
  have h1 := mul_le_mul_of_nonneg_left (ha a) hd.le
  have h2 := mul_le_mul_of_nonneg_left (hb (-d)) ha'.le
  have had : a * d = t ^ 2 := by unfold a d; linear_combination t^2 * hs
  have ha2 : 1 - a = e * (e-t) := by unfold a; nlinarith
  have h3 : 4 * t ^ 2 * C ≤ 4 * t ^ 2 * (a+d) * X + 4 * t ^ 2 * a * C + (a+d)*M := by
    rw [← hc] at h1 ⊢
    rw [← had]
    linarith only [h1,h2]
  apply (mul_le_mul_iff_right₀ (add_pos ha' hd)).mp
  have hx : (a+d) * (2*t*(e-t)*C) = 4*t^2*(1-a)*C := by
    rw [ha2,show a+d = 2*t*e by unfold a d; ring]
    ring
  rw [hx]
  linarith only [h3]

theorem hop_uncertainty (h : Domain b.side ψ) (hp : p ≠ 0) :
    (occupation ψ 0 - occupation ψ p) / b.N * (peak b.side p - energy b.side p) / 2 ≤
      energy b.side p * occupation ψ p + structureFactor p ψ / (4 * energy b.side p) := by
  have hm := hop_comm h p
  have hn := b.num_pos
  have ht := energy_pos b.side_pos hp
  have hv : mass (densityMode (-p) ψ) = mass (densityMode p ψ) :=
    (div_left_inj₀ hn.ne').mp (structure_neg h p)
  have hh := two_squares ht (peak_large b.side p) (peak_sq b.side p) (hop_density_comm h p)
    (X := mass (hop 0 p ψ)) (M := mass (densityMode p ψ))
    (fun a ↦ by
      rw [show mass (hop 0 p ψ) + (occupation ψ 0 - occupation ψ p) =
        mass (hop p (-p) ψ) by linarith only [hm]]
      exact dot_young (h.hop p (-p)) (h.density p) a)
    (fun a ↦ hv ▸ dot_young (h.hop 0 p) (h.density (-p)) a)
  have hb := mul_le_mul_of_nonneg_left (hop_bound h p) (sq_nonneg (energy b.side p))
  rw [structureFactor]
  field_simp
  linarith only [hh,hb]

def balance (b : Box) (ψ : Amp b.N) (p : Wave) :=
  energy b.side p * (outside ψ p - reference b.side p) + excess b ψ p / 4

theorem reference_min {ℓ : ℝ} (hℓ : 0 < (ℓ : ℝ)) (hp : p ≠ 0) :
    energy ℓ p * reference ℓ p + targetS ℓ p / (4 * energy ℓ p) =
      (peak ℓ p - energy ℓ p) / 2 := by
  have ht := energy_pos hℓ hp
  have he := peak_pos ℓ p
  have hr : radius ℓ p ≠ 0 := by intro h; simp [energy,h] at ht
  have h1 : energy ℓ p * reference ℓ p = (peak ℓ p - energy ℓ p) / 2 - 1 / (4 * peak ℓ p) :=
    radial_bog hr
  rw [h1,targetS]
  field_simp
  ring

theorem balance_eq (b : Box) (ψ : Amp b.N) (hp : p ≠ 0) :
    balance b ψ p = energy b.side p * occupation ψ p +
      structureFactor p ψ / (4 * energy b.side p) - (peak b.side p - energy b.side p) / 2 := by
  rw [balance, outside, ite_eq_right hp, excess, ← reference_min b.side_pos hp]
  ring

@[simp] theorem balance_zero (b : Box) (ψ : Amp b.N) : balance b ψ 0 = 0 := by
  simp [balance, excess]

theorem occupation_le_all (h : Ground b ψ) (hp : p ≠ 0) :
    occupation ψ p ≤ b.N * (1 - qZero ψ) := by
  have hm := excitation_number b.num_pos h.1 h.2.2.1
  rw [← hm.tsum_eq]
  simpa only [outside, ite_eq_right hp] using
    hm.summable.le_tsum p (fun q _ ↦ outside_nonneg _ _)

theorem balance_floor (h : Ground b ψ) (p : Wave) :
    -balance b ψ p ≤ (1 - qZero ψ) * green b.side p := by
  by_cases hp : p = 0
  · simp [hp]
  have h1 := hop_uncertainty (b := b) h.1 hp
  have hq := (qZero_bounds b.num_pos h.1 h.2.2.1).2
  have h2 : 1 - 2 * (1 - qZero ψ) ≤ (occupation ψ 0 - occupation ψ p) / b.N := by
    have hm := occupation_le_all h hp
    rw [le_div_iff₀ b.num_pos]
    have he : (b.N : ℝ) * qZero ψ = occupation ψ 0 := by rw [qZero, mul_div_cancel₀ _ b.num_pos.ne']
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr (peak_large b.side p).le)
  have h4 : peak b.side p - energy b.side p ≤ green b.side p :=
    (plasma_diff_le _).trans (one_div_le_one_div_of_le
      (energy_pos b.side_pos hp) (peak_large b.side p).le)
  rw [balance_eq b ψ hp]
  linarith only [h1, h3, mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hq)]

theorem balance_ir (b : Box) (ψ : Amp b.N) (p : Wave) :
    energy b.side p * outside ψ p ≤ max 0 (balance b ψ p) + 1 / 2 := by
  by_cases hp : p = 0
  · simp [hp]
  have hh : peak b.side p - energy b.side p ≤ 1 :=
    (plasma_diff_le _).trans (one_div_le_one_div_of_le one_pos (one_le_plasma _)
      |>.trans_eq (one_div_one : (1:ℝ) / 1 = 1))
  have hv := div_nonneg (structure_nonneg p ψ)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (energy_nonneg b.side p))
  rw [balance_eq b ψ hp, outside, ite_eq_right hp]
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  linarith only [hh,hv]

end CoulombBEC
