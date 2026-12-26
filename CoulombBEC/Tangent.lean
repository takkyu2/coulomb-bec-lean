module

public import CoulombBEC.Third

/-!
# A static structure lower bound from the density spectrum
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {a : ℝ}

theorem cubic_tangent {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) :
    3 * a ^ 2 * u ≤ u ^ 3 + 2 * a ^ 3 := by
  have : 0 ≤ (u - a) ^ 2 * (u + 2 * a) := by positivity
  linarith

theorem moment_tangent (h : Ground b ψ) (hc : Complete b S) (p : Wave)
    (ha : 0 ≤ a) :
    3 * a ^ 2 * (shiftForm b.side (form b.side ψ) (densityMode p ψ) (densityMode p ψ) / b.N)
      ≤ currentForm b ψ p / b.N + 2 * a ^ 3 * structureFactor p ψ := by
  have hs : HasSum (fun i : S ↦ weightAt b ψ p i.val) (structureFactor p ψ) :=
    (hc.parseval (h.1.density p) (h.2.1.density p)).div_const (b.N : ℝ)
  have h1 := (response_moment h hc p).mul_left (3 * a ^ 2)
  have h3 := (response_third h hc p).add (hs.mul_left (2 * a ^ 3))
  rw [← h1.tsum_eq, ← h3.tsum_eq]
  refine h1.summable.tsum_le_tsum ?_ h3.summable
  intro i
  have hu : 0 ≤ gap b ψ i.val := h.gap_nonneg hc.1 i
  linarith only [mul_le_mul_of_nonneg_left (cubic_tangent hu ha) (weightAt_nonneg b ψ p i.val)]

theorem static_tangent (h : Ground b ψ) (hp : p ≠ 0) (ha : 0 ≤ a) :
    3 * a ^ 2 * energy b.side p ≤
      energy b.side p * (energy b.side p ^ 2 + 1 - 1 / b.N +
        6 * energy b.side p * deviation b ψ / b.density) +
      2 * a ^ 3 * structureFactor p ψ := by
  obtain ⟨S, hc⟩ := complete_exists b
  have h1 := moment_tangent h hc p ha
  have h2 := moment_tangent h hc (-p) ha
  rw [structure_neg h.1] at h2
  have he := add_le_add h1 h2
  rw [← mul_add, ← add_div, h.eigen.pair_sum, add_add_add_comm (currentForm _ _ _ / _), ← add_div] at he
  have hn := b.num_pos
  have hh := div_le_div_of_nonneg_right (third_upper h hp) hn.le
  rw [show 2 * (b.N : ℝ) * energy b.side p / b.N = 2 * energy b.side p by field_simp] at he
  have aux (x : ℝ) : 2 * b.N * energy b.side p * x / b.N = 2 * energy b.side p * x := by field_simp
  rw [aux] at hh
  linarith only [he, hh]

theorem static_coarse (h : Ground b ψ) (hp : p ≠ 0) :
    2 * energy b.side p ^ 2 * (1 - structureFactor p ψ) ≤
      1 + 6 * energy b.side p * deviation b ψ / b.density := by
  have ht := energy_pos b.side_pos hp
  have he := static_tangent h hp ht.le
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith [div_nonneg ht.le b.num_pos.le, mul_nonneg ht.le (one_div_nonneg.mpr b.num_pos.le)]

theorem static_fine (h : Ground b ψ) (hp : p ≠ 0) :
    let t := energy b.side p
    let e := plasma (radius b.side p)
    t / e - structureFactor p ψ ≤
      3 * t ^ 2 * deviation b ψ / (b.density * e ^ 3) := by
  have ht := energy_pos b.side_pos hp
  have he := plasma_pos (radius b.side p)
  have hd := b.density_pos
  have hh := static_tangent h hp he.le
  have hu : plasma (radius b.side p) ^ 2 = 1 + energy b.side p ^ 2 := by
    rw [plasma_sq, energy]
    ring
  dsimp
  have hp' := mul_nonneg ht.le (one_div_nonneg.mpr b.num_pos.le)
  apply (mul_le_mul_iff_right₀ (pow_pos he 3)).mp
  rw [show plasma (radius b.side p) ^ 3 *
      (energy b.side p / plasma (radius b.side p) - structureFactor p ψ) =
      plasma (radius b.side p) ^ 2 * energy b.side p -
        plasma (radius b.side p) ^ 3 * structureFactor p ψ by field_simp,
    show plasma (radius b.side p) ^ 3 *
      (3 * energy b.side p ^ 2 * deviation b ψ / (b.density * plasma (radius b.side p) ^ 3)) =
      3 * energy b.side p ^ 2 * deviation b ψ / b.density by field_simp]
  simp only [div_eq_mul_inv] at hh hp' ⊢
  linarith only [hh, hp', congrArg (fun x ↦ energy b.side p * x) hu]

end CoulombBEC
