module

public import CoulombBEC.HeatTime

/-!
# Low-frequency remainder of the one-body function without division by the mesh
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {M ℓ L : ℝ} {b : Box} {ψ : Amp b.N} {r : Site}

theorem chord_identity (r : Site) (p : Wave) :
    ‖waveFn p r - 1‖^2 = 2 * (1 - waveCos r p) := by
  have he := complex_sq_re_im (waveFn p r)
  rw [wave_norm,one_pow] at he
  rw [complex_sq_re_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    waveCos_eq]
  linarith only [he]

theorem one_cos_nn (r : Site) (p : Wave) : 0 ≤ 1-waveCos r p :=
  sub_nonneg.mpr (abs_le.mp (waveCos_le r p)).2

theorem ChordBound.cost (hr : ChordBound ℓ r L) (p : Wave) :
    1-waveCos r p ≤ L * energy ℓ p := by
  have he := hr p
  rw [chord_identity] at he
  linarith only [one_cos_nn r p,he]

theorem zero_chord (ℓ : ℝ) : ChordBound ℓ 0 0 := by
  intro p
  simp

theorem heat_decay (hM : 0 < M) {t : ℝ} :
    Real.exp (-M * t) * t ≤ 1/M := by
  rw [neg_mul,Real.exp_neg,inv_mul_eq_div,div_le_div_iff₀ (Real.exp_pos _) hM]
  linarith only [Real.add_one_le_exp (M*t)]

def particleDifference (b : Box) (ψ : Amp b.N) (p : Wave) :=
  (occupation ψ p - reference b.side p) / b.volume

theorem particle_mul (b : Box) (ψ : Amp b.N) :
    (fun p ↦ energy b.side p * particleDifference b ψ p) = kineticVariation b ψ := by
  ext p
  rw [particleDifference,kineticVariation,← mul_sub,mul_div_assoc]

theorem heat_rem_point (b : Box) (ψ : Amp b.N) (hM : 0 < M)
    (hL : 0 ≤ L) (hr : ChordBound b.side r L) (p : Wave) :
    |(1 - waveCos r p) * Real.exp (-M * energy b.side p) * particleDifference b ψ p| ≤
      L * (waveCos 0 p * Real.exp (-M * energy b.side p) * kineticVariation b ψ p +
        2 / M * (reference b.side p / b.volume)) := by
  have he : waveCos 0 p = 1 := by simp [waveCos]
  rw [he,one_mul,abs_mul,abs_mul,abs_of_nonneg (one_cos_nn r p),abs_of_pos (Real.exp_pos _)]
  have hx : |particleDifference b ψ p| ≤ particleDifference b ψ p +
      2 * (reference b.side p / b.volume) := by
    rw [particleDifference,abs_div,abs_of_pos b.vol_pos,← mul_div_assoc,← add_div]
    refine div_le_div_of_nonneg_right (abs_le.mpr ?_) b.vol_pos.le
    constructor <;> linarith only [occupation_nonneg ψ p,reference_nonneg b.side p]
  have ha := mul_le_mul
    (mul_le_mul_of_nonneg_right (hr.cost p) (Real.exp_pos (-M * energy b.side p)).le)
    hx (abs_nonneg _) (by have := energy_nonneg b.side p; positivity)
  refine ha.trans ?_
  have hh := mul_le_mul_of_nonneg_right (heat_decay (t := energy b.side p) hM)
    (div_nonneg (reference_nonneg b.side p) b.vol_pos.le)
  have hx' := congrFun (particle_mul b ψ) p
  rw [← hx']
  linear_combination 2*L*hh

end CoulombBEC
