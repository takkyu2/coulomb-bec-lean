module

public import CoulombBEC.WeightedKernel

/-!
# A coefficient majorant for both terms of the differentiated current
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {ℓ P : ℝ} {c : Wave → ℝ} {t : Finset Wave} {p : Wave}

theorem drift_coord_le (ℓ : ℝ) (p : Wave) (c : Wave → ℝ) (a : Fin 3) :
    waveD ℓ a c p ^ 2 ≤ c p^2 * energy ℓ p := by
  rw [waveD,mul_pow,energy_components]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i ↦ ((p i:ℝ) * mesh ℓ)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ a)) (sq_nonneg _)

theorem field_coord_le (h : c p^2 ≤ green ℓ p) (a : Fin 3) :
    |waveD ℓ a c p| ≤ 1 := by
  have hh := (drift_coord_le ℓ p c a).trans (coefficient_energy ℓ p h)
  exact abs_le.mpr (by constructor <;> nlinarith only [hh])

theorem switched_sq (h : c p^2 ≤ green ℓ p) :
    switched ℓ c p ^ 2 ≤ green ℓ p := by
  rw [switched,div_pow,div_le_iff₀ (pow_pos (peak_pos _ _) _)]
  exact h.trans (le_mul_of_one_le_right (green_nonneg _ _) (one_le_pow₀ (one_le_plasma _)))

theorem oscillatorLoad_bound (b : Box) (ht : underRadius b.side P t) (hP : 0 < P)
    (hz : 0 ∉ t) (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) :
    |oscillatorLoad b.side t c| ≤ b.volume * modeBudget P := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (ht.card b.side_pos hP hz))
  rw [show (t.card:ℝ) = ∑ _p ∈ t, (1:ℝ) by simp]
  refine sum_le_sum fun p hp ↦ ?_
  have he := peak_pos b.side p
  have hu : energy b.side p ≤ peak b.side p ^ 2 := by
    rw [peak_sq]
    nlinarith only [sq_nonneg (energy b.side p - 1)]
  have hh : (switched b.side c p * energy b.side p)^2 ≤ 1 := by
    rw [switched,div_mul_eq_mul_div,div_pow,div_le_iff₀ (by positivity),one_mul,
      mul_pow,sq (energy b.side p),← mul_assoc]
    exact (mul_le_of_le_one_left (energy_nonneg _ _)
      (coefficient_energy _ _ (hc p hp))).trans hu
  exact abs_le.mpr (by constructor <;> nlinarith only [hh])

theorem kernel_cap (b : Box) (ht : underRadius b.side P t) (hP : 0 < P)
    (hz : 0 ∉ t) (hc : ∀ q ∈ t, |c q| ≤ 1)
    (i k : Fin N) (X : Torus N) :
    ‖kernelValue t c i k X‖ ≤ b.volume * modeBudget P := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (ht.card b.side_pos hP hz))
  rw [show (t.card:ℝ) = ∑ _p ∈ t, (1:ℝ) by simp]
  exact sum_le_sum fun p hp ↦ by simpa [character_norm] using hc p hp

theorem Ground.field_coord_power {b : Box} {ψ : Amp b.N} (h : Ground b ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P)
    (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) (a : Fin 3) :
    fieldPower t (waveD b.side a c) ψ ≤ P^2 * ((b.N:ℝ)^2 * b.volume * electricCost P) := by
  refine h.electric_scaled hl hd ht hP (pow_pos hP 2) (fun p hp ↦ ?_)
  exact (drift_coord_le b.side p c a).trans ((mul_le_mul (hc p hp) (ht p hp)
    (energy_nonneg _ _) (green_nonneg _ _)).trans_eq (mul_comm ..))

end CoulombBEC
