module

public import CoulombBEC.Moments
public import CoulombBEC.PotentialMoment
public import CoulombBEC.KineticMoment

/-!
# Third-moment identity and the many-particle bootstrap input
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {p : Wave}

theorem current_dot (h : Regular b.side ψ) (p : Wave) :
    dot (current b.side p ψ) (current b.side p ψ) +
      dot ψ (second b.side p ψ) = 0 := by
  rw [second, current_adjoint h.domain (h.current p)]
  ring

theorem third_identity (h : Ground b ψ) (p : Wave) :
    currentForm b ψ p + currentForm b ψ (-p) =
      kineticMoment b.side p ψ +
      (∑' q, curvature b.side p q * pairs ψ ψ q) / (4 * (b.N : ℝ)) := by
  have hr := h.eigen.regular
  have hp := h.eigen.strong (hr.second p) (h.2.1.second _ _)
  have hm := h.eigen.strong (hr.second (-p)) (h.2.1.second _ _)
  rw [shiftForm_swap] at hm
  have h1 := congrArg (fun a ↦ form b.side ψ * a) (current_dot hr p)
  have h2 := congrArg (fun a ↦ form b.side ψ * a) (current_dot hr (-p))
  rw [dot_swap ψ (second _ _ _)] at h2
  unfold currentForm shiftForm at *
  linarith only [h1, h2, hp, hm, kinetic_moment hr p, potential_moment hr p]

theorem signed_structure (h : Ground b ψ) :
    (∑' q, (structureFactor q ψ - 1) / energy b.side q) ≤ -4 * kinetic b.side ψ := by
  have hh := ground_energy_nonpos h
  rw [form, (coulomb_identity b.side_pos h.1 b.num_pos h.2.2.1).2] at hh
  linarith

theorem kinetic_by_deviation (h : Ground b ψ) :
    4 * kinetic b.side ψ ≤ b.volume * deviation b ψ := by
  have hs := (coulomb_identity b.side_pos h.1 b.num_pos h.2.2.1).1
  have hh := (abs_le.mp (abs_tsum (Summable.of_abs hs))).1
  rw [← deviation_sum]
  linarith only [hh, signed_structure h]

theorem third_upper (h : Ground b ψ) (hp : p ≠ 0) :
    currentForm b ψ p + currentForm b ψ (-p) ≤
    2 * b.N * energy b.side p *
      (energy b.side p ^ 2 + 1 - 1 / b.N + 6 * energy b.side p * deviation b ψ / b.density) := by
  let t := energy b.side p
  have hn := b.num_pos
  have hv := b.vol_pos
  have he : 2 * b.N * t *
      (t ^ 2 + 1 - 1 / b.N + 6 * t * deviation b ψ / b.density) =
      2 * b.N * t ^ 3 + 2 * t * (b.N - 1) + 12 * t ^ 2 * (b.volume * deviation b ψ) := by
    rw [Box.density]
    field_simp
    ring
  have hk := kinetic_moment_le h.eigen.regular p
  rw [h.2.2.1] at hk
  have hc := (abs_le.mp (curvature_remainder h hp)).2
  have ht := mul_le_mul_of_nonneg_left (kinetic_by_deviation h) (sq_nonneg t)
  rw [third_identity h p, he]
  unfold t at *
  linarith only [hc, ht, hk]

end CoulombBEC
