module

public import CoulombBEC.DensityForce

/-!
# One-sided second moment and the unweighted current residual
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {b : Box} {ψ : Amp b.N} {p : Wave}

theorem current_reflect (ℓ : ℝ) (p : Wave) (f : Amp N) :
    reflect (current ℓ p f) = current ℓ (-p) (reflect f) := by
  ext x
  simp only [reflect,current_apply,kick_neg,sub_neg_eq_add,
    velocity,energy_neg,twiceDot_neg_left]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [show -x - kick i p = -(x + kick i p) by abel, Pi.neg_apply,twiceDot_neg]

theorem Ground.third_single (h : Ground b ψ) (hd : 1 ≤ b.density) (hp : p ≠ 0) :
    currentForm b ψ p ≤ b.N * energy b.side p * peak b.side p ^ 2 +
    (6 * staticConstant/b.density) * b.N * energy b.side p^2 := by
  have hn := b.num_pos
  have hm : currentForm b ψ (-p) = currentForm b ψ p := by
    rw [currentForm,currentForm,← show reflect (current b.side p ψ) = current b.side (-p) ψ by
      rw [current_reflect,h.even],shiftForm_diag,shiftForm_diag,form_reflect,mass_reflect]
  have ht := normalized_third h hp hd
  rw [hm,← add_div,div_le_iff₀ hn] at ht
  have hx := energy_nonneg b.side p
  have hN : 0 ≤ 2 * energy b.side p * (1 / b.N) * b.N := by positivity
  linear_combination ht/2 + hN/2

theorem Ground.current_density (h : Ground b ψ) (p : Wave) :
    dot (densityMode p ψ) (current b.side p ψ) = b.N * energy b.side p := by
  rw [dot_swap,← h.eigen.current_eq _ (h.1.density _) (h.2.1.density _) p,
    signed_fsum h.eigen (Or.inl h.even)]

theorem Ground.second_inequality (h : Ground b ψ) (hd : 1 ≤ b.density) (hp : p ≠ 0) :
    mass (current b.side p ψ) ≤ b.N * energy b.side p * peak b.side p +
      (3 * staticConstant/b.density) * b.N * energy b.side p ^ 2 / peak b.side p := by
  have hj := h.eigen.regular.current p
  have hq := h.1.density p
  have he := peak_pos b.side p
  have hg := h.bottom.nonneg (hj.add (hq.scalar (-peak b.side p)))
  rw [shiftForm_square b.side_pos hq hj,h.eigen.current_eq _ hj (h.2.1.current _ _) p,
    dot_self,signed_fsum h.eigen (Or.inl h.even)] at hg
  apply (mul_le_mul_iff_right₀ he).mp
  rw [mul_add,mul_div_cancel₀ _ he.ne']
  have hu := h.third_single hd hp
  unfold currentForm at hu
  linear_combination hg/2 + hu/2

def currentDiff (ℓ : ℝ) (p : Wave) (f : Amp N) :=
  densityMode p f - (peak ℓ p)⁻¹ • current ℓ p f

theorem Ground.current_error (h : Ground b ψ) (hd : 1 ≤ b.density) (hp : p ≠ 0) :
    mass (currentDiff b.side p ψ) ≤ (b.N:ℝ)*energy b.side p *
      (|excess b ψ p| + 3*staticConstant/b.density) := by
  have hn := b.num_pos
  have ht := energy_pos b.side_pos hp
  have he := peak_pos b.side p
  have h₁ : 1 ≤ peak b.side p := one_le_plasma _
  have hx : energy b.side p ≤ peak b.side p ^ 3 :=
    (show energy b.side p < peak b.side p from plasma_gt_sq _).le.trans (le_self_pow₀ h₁ (by decide))
  have hz := mul_le_mul_of_nonneg_left hx (show 0 ≤
      3*staticConstant/b.density*b.N*energy b.side p by
      have := staticConstant_pos
      have := b.density_pos
      positivity)
  have hs := mul_le_mul_of_nonneg_left (le_abs_self (excess b ψ p)) (mul_pos hn ht).le
  have ha : (b.N:ℝ)*energy b.side p*excess b ψ p =
      mass (densityMode p ψ) - b.N * energy b.side p / peak b.side p := by
    rw [excess,structureFactor,targetS]
    field_simp
  rw [ha] at hs
  rw [currentDiff,mass_sub (h.1.density _) ((h.eigen.regular.current _).scalar _),
    mass_scale,dot_mul,h.current_density]
  apply (mul_le_mul_iff_right₀ (pow_pos he 3)).mp
  have hy := mul_le_mul_of_nonneg_left (h.second_inequality hd hp) he.le
  rw [mul_add,mul_div_cancel₀ _ he.ne'] at hy
  have hr := mul_le_mul_of_nonneg_left hs (pow_pos he 3).le
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) hy + hz + hr

end CoulombBEC
