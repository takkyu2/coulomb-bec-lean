module

public import CoulombBEC.TurnBounds

/-!
# Uniform inverse square bound and the improved interior inverse distance bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def rawCost := 24 * forceBudget + 6 * turnBudget

theorem rawCost_nn : 0 ≤ rawCost := by
  have := forceBudget_nn
  have := turnBudget_nn
  unfold rawCost
  positivity

namespace SmallBand
variable (h : SmallBand ℓ R ε p)
include h

theorem raw_cap (hr : 0 < sep ℓ i j X) (hx : sep ℓ i j X ≤ R) (a : Three) :
    ‖rawTurn ℓ R ε p i j a X‖ ≤ rawCost * energy ℓ p / sep ℓ i j X^2 := by
  have ha := radius_nonneg ℓ p
  have hf := forceBudget_nn
  have hu := h.proj_estimate hr p
  rw [rawTurn,rawPair]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  simp only [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,character_norm,mul_one,
    Complex.norm_ofNat]
  refine (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (waveCoord_le _ _ _) (by norm_num)) hu.1
      (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (phase_gap h.side i j p X) (by norm_num)) (hu.2 (i,a))
      (norm_nonneg _) (by positivity))) (mul_le_mul_of_nonneg_left
        (h.div_estimate hr hx a) (by norm_num))).trans_eq ?_
  unfold rawCost energy
  field_simp
  ring

theorem raw_cancel (hx : OpenShell ℓ R ε i j X) (a : Three) :
    ‖rawTurn ℓ R ε p i j a X - 2*Complex.I*character (kick i p) X*↑(flowLead ℓ R ε p i j a X)‖ ≤
      rawCost * energy ℓ p * radius ℓ p / sep ℓ i j X := by
  have hr := hx.nonzero
  have hs : sep ℓ i j X ≤ R := by linarith [hx.upper,h.pos]
  have hf := forceBudget_nn
  have ht := radius_nonneg ℓ p
  have he : 0 ≤ energy ℓ p := sq_nonneg _
  rw [hx.cancel_spin,norm_mul,norm_neg,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [norm_mul,character_norm,one_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul (hx.phase_expansion (h.phase_size hs)) ((h.proj_estimate hr p).2 (i,a))
      (norm_nonneg _) (by positivity)) (h.spin_estimate hr hs a)) (by norm_num)).trans ?_
  calc
    _ = (6 * forceBudget + 6 * turnBudget) * energy ℓ p * radius ℓ p / sep ℓ i j X := by
      field_simp
      ring
    _ ≤ _ := by gcongr; unfold rawCost; linarith

end SmallBand

end CoulombBEC
