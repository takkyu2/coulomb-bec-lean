module

public import CoulombBEC.Drift

/-!
# The minimizing coefficient in the Fourier representation of the logarithmic drift
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {t : Finset Wave} {c : Wave → ℝ} {P R ℓ : ℝ} {p : Wave}

/-- (e_p - t_p)/(2 t_p), defined to vanish at zero. -/
def screening (ℓ : ℝ) (p : Wave) := (peak ℓ p - energy ℓ p) / (2 * energy ℓ p)

theorem screening_pos (hl : 0 < ℓ) (hp : p ≠ 0) : 0 < screening ℓ p :=
  div_pos (sub_pos.mpr (plasma_gt_sq _)) (mul_pos two_pos (energy_pos hl hp))

theorem screening_small (hl : 0 < ℓ) (hp : p ≠ 0) :
    screening ℓ p * energy ℓ p ≤ 1 := by
  have ht := energy_pos hl hp
  rw [screening,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hh : peak ℓ p - energy ℓ p ≤ 1 :=
    (plasma_diff_le _).trans (one_div_le_one_div_of_le one_pos (one_le_plasma _)
      |>.trans_eq (one_div_one : (1:ℝ) / 1 = 1))
  nlinarith only [hh,ht]

theorem drift_square (ℓ : ℝ) (p : Wave) (c : Wave → ℝ) :
    ∑ a, waveD ℓ a c p ^ 2 = (c p)^2 * energy ℓ p := by
  simp only [waveD,mul_pow,← mul_sum,energy_components]

theorem drift_screened (hl : 0 < ℓ) (hp : p ≠ 0) (a : Fin 3) :
    waveD ℓ a (screening ℓ) p ^ 2 ≤ green ℓ p := by
  have ht := energy_pos hl hp
  have hh := single_le_sum (f := fun i ↦ (waveD ℓ i (screening ℓ) p)^2)
    (fun _ _ ↦ sq_nonneg _) (mem_univ a)
  rw [drift_square] at hh
  refine hh.trans ?_
  rw [green,le_div_iff₀ ht, mul_assoc,← sq,← mul_pow]
  simpa using pow_le_pow_left₀ (mul_pos (screening_pos hl hp) ht).le (screening_small hl hp) 2

theorem drift_target (hl : 0 < ℓ) (hp : p ≠ 0) :
    screening ℓ p ^ 2 * energy ℓ p * targetS ℓ p = energy ℓ p * reference ℓ p := by
  have ht := energy_pos hl hp
  have he := peak_pos ℓ p
  rw [screening,targetS,
    show reference ℓ p = (peak ℓ p-energy ℓ p)^2/(4*energy ℓ p*peak ℓ p) from rfl]
  field_simp
  ring

theorem drift_signal (hl : 0 < ℓ) (hp : p ≠ 0) :
    screening ℓ p * energy ℓ p * (1 - targetS ℓ p) = 2 * (energy ℓ p * reference ℓ p) := by
  have ht := energy_pos hl hp
  have he := peak_pos ℓ p
  rw [← drift_target hl hp,screening,targetS]
  field_simp

theorem drift_deviation (b : Box) (ψ : Amp b.N) (hp : p ≠ 0)
    (hu : energy b.side p ≤ P^2) :
    2 * (energy b.side p * reference b.side p) ≤
      screening b.side p * energy b.side p * (1 - structureFactor p ψ) +
        P^2 * |excess b ψ p| := by
  have ht := energy_pos b.side_pos hp
  rw [← drift_signal b.side_pos hp,← sub_le_iff_le_add',← mul_sub,sub_sub_sub_cancel_left]
  have he : structureFactor p ψ - targetS b.side p = energy b.side p * excess b ψ p := by
    rw [excess,mul_div_cancel₀ _ ht.ne']
  rw [he,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by
    have := screening_pos b.side_pos hp; positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left ht.le
    (screening_small b.side_pos hp)).trans hu) (abs_nonneg _)

end CoulombBEC
