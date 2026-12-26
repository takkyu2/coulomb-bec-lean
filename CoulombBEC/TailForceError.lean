module

public import CoulombBEC.TailForceSplit

/-!
# Energy cost of replacing the long-range force by one density mode
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {ψ : Amp b.N} {R P : ℝ} {p : Wave}

def coreError := coreMass unitCore / (4*π)

theorem smoothFactor_close (hr : 0 < R) (ℓ : ℝ) (p : Wave) :
    |1 - smoothFactor ℓ R p| ≤ energy ℓ p * R^2 * coreError := by
  let k := point (mesh ℓ) p
  have ht : 1 - smoothFactor ℓ R p =
      energy ℓ p * R^2 * radTransform unitCore (R • k) / (4*π) := by
    have h := (cut_flat hr).point_charge k
    rw [cutProfile,stretch_transform hr] at h
    change 1 - radTransform (deriv (deriv _)) k / (4*π) =
      ‖k‖^2 * R^2 * radTransform unitCore (R • k) / (4*π)
    field_simp
    unfold cutProfile
    linarith only [h]
  have he := energy_nonneg ℓ p
  rw [ht,abs_div,abs_of_pos (by positivity : 0 < 4*π),abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ energy ℓ p * R^2),coreError,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (unitCore_flat.bound _) (by positivity)) (by positivity)

def tailError (b : Box) (R : ℝ) (p : Wave) :=
  96 * slopeCostAt b.side R p * b.volume * electricCost 2 +
    2 * (energy b.side p * R^2 * coreError)^2 * (b.N * energy b.side p)

def finiteDiff (b : Box) (R P : ℝ) (p : Wave) (ψ : Amp b.N) :=
  finiteForce b R P p ψ - densityMode p ψ

theorem Ground.finiteDiff_reg (h : Ground b ψ) (R P : ℝ) (p : Wave) :
    Domain b.side (finiteDiff b R P p ψ) ∧ Boson (finiteDiff b R P p ψ) :=
  ⟨((h.1.probe _ _ _).scalar _).sub (h.1.density p),
    ((h.2.1.pairProbe _ _ _).scalar _).sub (h.2.1.density p)⟩

theorem Ground.finiteDiff_estimate (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hp : p ≠ 0) (hr : 0 < R) (hu : energy b.side p ≤ P^2) :
    shiftForm b.side (form b.side ψ) (finiteDiff b R P p ψ) (finiteDiff b R P p ψ) ≤
    tailError b R p := by
  let a := 1 - smoothFactor b.side R p
  have hh : finiteDiff b R P p ψ =
      finiteRest b R P p ψ + (-a) • densityMode p ψ := by
    rw [finiteDiff,finite_split b R P hp,finiteFactor,ite_eq_left hu]
    ext x
    simp only [a,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hx := h.1.finiteRest R P p
  have hy := h.1.density p
  have hm := h.bottom.nonneg (hx.add (hy.scalar a))
  rw [shiftForm_square b.side_pos hy hx,signed_fsum h.eigen (Or.inl h.even)] at hm
  rw [hh,shiftForm_square b.side_pos hy hx,signed_fsum h.eigen (Or.inl h.even),tailError]
  have ha : a^2 ≤ (energy b.side p * R^2 * coreError)^2 :=
    sq_le_sq.mpr ((smoothFactor_close hr b.side p).trans (le_abs_self _))
  have he := h.finite_rest_bound hl hd hr P hp
  have hn := mul_nonneg b.num_pos.le (energy_nonneg b.side p)
  linarith only [hm,he,mul_le_mul_of_nonneg_right ha hn]

end CoulombBEC
