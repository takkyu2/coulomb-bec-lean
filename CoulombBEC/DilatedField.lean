module

public import CoulombBEC.DilatedSlope
public import CoulombBEC.ParticleSampling

/-!
# The force and Hessian symbols in the rescaled decay norm
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

theorem far_rescale (hR : 0 < R) (hr : 0 < r) (ℓ : ℝ) (p : Wave) :
    farSymbol ℓ (R/r) p = r * farSymbol (r*ℓ) R p := by
  rw [farSymbol,farSymbol,longSymbol,longSymbol,smooth hR hr,green_rescale _ hr,mul_pow]
  rw [mul_comm (r^3),← div_div]
  field_simp

theorem coord_rescale (hr : 0 < r) (ℓ : ℝ) (q : Wave) (a : Three) :
    waveCoord ℓ q a = r * waveCoord (r*ℓ) q a := by
  rw [waveCoord,waveCoord,mesh,mesh,mul_comm r ℓ,← div_div]
  field_simp

theorem grad_decay (hl : 0 < ℓ) (hR : 0 < R) (hr : 1 ≤ r) (a : Three) (t : Finset Wave) :
    FieldDecay (r*ℓ) (sampleSize ℓ R) (diffSymbol ℓ a (farSymbol ℓ (R/r))) t := by
  have hp := zero_lt_one.trans_le hr
  have he : diffSymbol ℓ a (farSymbol ℓ (R/r)) =
      fun q ↦ r^2 * diffSymbol (r*ℓ) a (farSymbol (r*ℓ) R) q := by
    funext q
    rw [diffSymbol,coord_rescale hp,far_rescale hR hp,diffSymbol]
    ring
  rw [he]
  apply scale_decay (far_grad_decay (mul_pos hp hl) hR a t)
  have := smoothSize_pos R
  rw [sampleSize,sampleSize,mul_pow]
  field_simp
  nlinarith [one_le_pow₀ hr (n:=2)]

theorem second_decay (hl : 0 < ℓ) (hR : 0 < R) (hr : 1 ≤ r) (a c : Three) (t : Finset Wave) :
    FieldDecay (r*ℓ) (sampleSize ℓ R)
      (diffSymbol ℓ a (diffSymbol ℓ c (farSymbol ℓ (R/r)))) t := by
  have hp := zero_lt_one.trans_le hr
  have he : diffSymbol ℓ a (diffSymbol ℓ c (farSymbol ℓ (R/r))) =
      fun q ↦ r^3 * diffSymbol (r*ℓ) a (diffSymbol (r*ℓ) c (farSymbol (r*ℓ) R)) q := by
    funext q
    rw [diffSymbol,coord_rescale hp,diffSymbol,coord_rescale hp ℓ q c,far_rescale hR hp,
      diffSymbol,diffSymbol]
    ring
  rw [he]
  apply scale_decay (far_second_decay (mul_pos hp hl) hR a c t)
  rw [sampleSize,sampleSize,mul_pow]
  field_simp
  exact le_rfl

end Zoom

end CoulombBEC
