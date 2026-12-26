module

public import CoulombBEC.Bootstrap

/-!
# Absorbing a positive coupling into the physical box length
-/

@[expose] public section
noncomputable section
open Real Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ r : ℝ} {f : Amp N}

def Box.rescale (b : Box) (hr : 0 < r) : Box :=
  ⟨b.N, r * b.side, b.particles, mul_pos hr b.side_pos⟩

theorem Box.volume_rescale (b : Box) (hr : 0 < r) :
    (b.rescale hr).volume = r ^ 3 * b.volume := mul_pow _ _ _

theorem Box.density_rescale (b : Box) (hr : 0 < r) :
    (b.rescale hr).density = b.density / r ^ 3 := by
  simp only [density, Box.rescale, volume, mul_pow]
  ring

theorem Box.high_rescale (b : Box) (hr : 0 < r) (hr' : r ≤ 1) (hd : 1 ≤ b.density) :
    1 ≤ (b.rescale hr).density := by
  rw [density_rescale, le_div_iff₀ (pow_pos hr 3), one_mul]
  exact (pow_le_one₀ hr.le hr').trans hd

theorem energy_rescale (ℓ : ℝ) (_hr : 0 < r) (p : Wave) :
    energy (r * ℓ) p = energy ℓ p / r ^ 2 := by
  rw [energy_components, energy_components, sum_div]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [mesh, mesh]
  ring

theorem green_rescale (ℓ : ℝ) (hr : 0 < r) (p : Wave) :
    green (r * ℓ) p = r ^ 2 * green ℓ p := by
  rw [green, green, energy_rescale ℓ hr, div_div_eq_mul_div]
  ring

theorem free_rescale (ℓ : ℝ) (hr : 0 < r) (x : Config N) :
    free (r * ℓ) x = free ℓ x / r ^ 2 := by simp only [free, energy_rescale ℓ hr, sum_div]

theorem Domain.rescale (hf : Domain ℓ f) (hr : 0 < r) : Domain (r * ℓ) f := by
  refine ⟨hf.1, ?_⟩
  simpa only [free_rescale ℓ hr, div_mul_eq_mul_div] using hf.2.div_const (r ^ 2)

theorem Domain.unscale (hf : Domain (r * ℓ) f) (hr : 0 < r) : Domain ℓ f := by
  simpa only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using hf.rescale (inv_pos.mpr hr)

theorem kinetic_rescale (ℓ : ℝ) (hr : 0 < r) (f : Amp N) :
    kinetic (r * ℓ) f = kinetic ℓ f / r ^ 2 := by
  simp only [kinetic, free_rescale ℓ hr, div_mul_eq_mul_div, tsum_div_const]

theorem interaction_rescale (ℓ : ℝ) (hr : 0 < r) (f g : Amp N) :
    interaction (green (r * ℓ)) f g = r ^ 2 * interaction (green ℓ) f g := by
  simp only [interaction, green_rescale ℓ hr, mul_assoc, tsum_mul_left, mul_div_assoc]

def coupled (ℓ g : ℝ) (f : Amp N) :=
  kinetic ℓ f + g * interaction (green ℓ) f f

theorem couple_rescale (ℓ : ℝ) (hr : 0 < r) (f : Amp N) :
    coupled ℓ (r ^ 4) f = r ^ 2 * form (r * ℓ) f := by
  rw [coupled, form, kinetic_rescale ℓ hr, interaction_rescale ℓ hr, mul_add,
    mul_div_cancel₀ _ (sq_pos_of_pos hr).ne']
  ring

/-- The comparison state belongs to the same fixed-N sector at both
couplings. No differentiability of the minimum is required. -/
theorem coupled_min {b : Box} {ψ : Amp b.N} (hr : 0 < r) (h : Ground (b.rescale hr) ψ)
    (φ : Amp b.N) (hd : Domain b.side φ) (hb : Boson φ) (hm : mass φ = 1) :
    coupled b.side (r ^ 4) ψ ≤ coupled b.side (r ^ 4) φ := by
  have he := h.2.2.2 φ (hd.rescale hr) hb
  change form (r * b.side) ψ * mass φ ≤ form (r * b.side) φ at he
  rw [hm, mul_one] at he
  rw [couple_rescale _ hr, couple_rescale _ hr]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end CoulombBEC
