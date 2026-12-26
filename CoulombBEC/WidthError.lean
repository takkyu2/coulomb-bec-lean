module

public import CoulombBEC.WidthScale

/-!
# Explicit uniform error function continuous through zero momentum
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε P M τ t d : ℝ}
variable {ψ : Amp b.N} {S : Set (Amp b.N)}

def widthError (d R P M τ t : ℝ) :=
  6*staticConstant*t/d + τ*(1+t^2) + 4/τ *
    (2*t * ((1+t^2)⁻¹ * reducedField d R P t +
      (1+t^2) * motionExpense d R 1) + radialExpense d R P M)

theorem spread_width (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hs : ShortMode b.side R p) (hP : 1 ≤ P) (hd : P^11 ≤ b.density)
    (hm : energy b.side p ≤ M) (hM : M ≤ P^2) (ht : 0 < τ) :
    spread b ψ p S ≤ widthError b.density R P M τ (energy b.side p) := by
  refine (canonical_width h hc hl hp hs hP hd hm hM ht).trans_eq ?_
  rw [widthError,reduced_field b.density_pos,reduced_motion,inv_pow,peak_sq]
  have he := energy_pos b.side_pos hp
  congr 3
  field_simp

end CoulombBEC
