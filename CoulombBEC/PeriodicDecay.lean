module

public import CoulombBEC.SmoothBonds

/-!
# Electric sampling hypotheses for first and second spatial derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}

def sampleSize (ℓ R : ℝ) := smoothSize R / (ℓ^3)^2

theorem sampleSize_pos (hl : 0 < ℓ) (R : ℝ) : 0 < sampleSize ℓ R :=
  div_pos (smoothSize_pos R) (by positivity)

theorem comp_energy (ℓ : ℝ) (q : Wave) (a : Three) : waveCoord ℓ q a ^ 2 ≤ energy ℓ q :=
  (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (waveCoord_le ℓ q a) 2)

theorem electric_symbol (hl : 0 < ℓ) (hr : 0 < R) (k : Wave → ℝ)
    (hk : ∀ q, (k q)^2 ≤ energy ℓ q * (1+energy ℓ q)) (t : Finset Wave) :
    FieldDecay ℓ (sampleSize ℓ R) (fun q ↦ k q * farSymbol ℓ R q) t := by
  intro q _
  by_cases hz : q = 0
  · simp [hz,farSymbol,longSymbol]
  have he := energy_pos hl hz
  have hu : (1+energy ℓ q)^6 * smoothFactor ℓ R q ^ 2 ≤ smoothSize R := by
    have ha := finiteFactor_le hr ℓ (radius ℓ q) q
    rwa [finiteFactor,ite_eq_left (show energy ℓ q ≤ radius ℓ q ^ 2 from le_rfl)] at ha
  apply decay_implies hl hz
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hk q) (sq_nonneg _)) (by positivity)).trans ?_
  rw [sampleSize,farSymbol,longSymbol,green]
  refine le_trans (b := (1+energy ℓ q)^6 * smoothFactor ℓ R q^2 / (ℓ^3)^2) ?_
    (div_le_div_of_nonneg_right hu (sq_nonneg _))
  exact le_of_eq (by field_simp)

theorem far_grad_decay (hl : 0 < ℓ) (hr : 0 < R) (a : Three) (t : Finset Wave) :
    FieldDecay ℓ (sampleSize ℓ R) (diffSymbol ℓ a (farSymbol ℓ R)) t :=
  electric_symbol hl hr (fun q ↦ waveCoord ℓ q a)
    (fun _ ↦ (comp_energy _ _ _).trans
      (le_mul_of_one_le_right (energy_nonneg _ _) (le_add_of_nonneg_right (energy_nonneg _ _)))) t

theorem far_second_decay (hl : 0 < ℓ) (hr : 0 < R) (a c : Three) (t : Finset Wave) :
    FieldDecay ℓ (sampleSize ℓ R) (diffSymbol ℓ a (diffSymbol ℓ c (farSymbol ℓ R))) t := by
  rw [show diffSymbol ℓ a (diffSymbol ℓ c (farSymbol ℓ R)) =
      (fun q ↦ waveCoord ℓ q a * waveCoord ℓ q c * farSymbol ℓ R q) by
        funext q; simp only [diffSymbol,mul_assoc]]
  refine electric_symbol hl hr (fun q ↦ waveCoord ℓ q a * waveCoord ℓ q c) (fun q ↦ ?_) t
  rw [mul_pow]
  exact mul_le_mul (comp_energy _ _ _) ((comp_energy _ _ _).trans
    (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _) (energy_nonneg _ _)

end CoulombBEC
