module

public import CoulombBEC.TurnField

/-!
# Changing the cutoff and switching the endpoint in the principal term
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

namespace OpenShell
variable (h : OpenShell ℓ R ε i j X)
include h

theorem lead_bound (p : Wave) (a : Three) :
    |flowLead ℓ R ε p i j a X| ≤ 11*energy ℓ p / sep ℓ i j X^2 := by
  have hr := h.nonzero
  have hp := radius_nonneg ℓ p
  simp only [flowLead,h.green,energy]
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_pow,abs_inv,abs_of_pos hr,abs_of_pos (show (0:ℝ)<6 by norm_num)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity))).trans ?_
  simp only [abs_mul,abs_pow,abs_of_nonneg hp,abs_of_pos (show (0:ℝ)<4 by norm_num)]
  calc
    _ ≤ 6 * (sep ℓ i j X * radius ℓ p)^2 * sep ℓ i j X * (sep ℓ i j X)⁻¹^5 +
        (4 * (sep ℓ i j X * radius ℓ p) * radius ℓ p + radius ℓ p^2 * sep ℓ i j X) *
          (sep ℓ i j X)⁻¹^3 := by
      gcongr <;> first | exact h.y_norm _ | exact h.arg_bound _ | exact waveCoord_le _ _ _
    _ = _ := by field_simp; ring

theorem lead_change {δ : ℝ} (hg : OpenShell ℓ δ ε i j X) (p : Wave) (a : Three) :
    flowLead ℓ δ ε p i j a X = flowLead ℓ R ε p i j a X := by
  simp only [flowLead,h.green,hg.green]

theorem lead_swap (p : Wave) (a : Three) :
    flowLead ℓ R ε p j i a X = -flowLead ℓ R ε p i j a X := by
  simp only [flowLead,h.green,h.reverse.green,sep_swap ℓ i j X,h.arg_reverse,h.coord_reverse]
  ring

end OpenShell

end CoulombBEC
