module

public import CoulombBEC.FarForceBudget
public import CoulombBEC.ForceWidth

/-!
# Physical one-mode error with no volume or lower momentum condition
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {P M τ : ℝ} {S : Set (Amp b.N)}

def fullExpense (d R P t : ℝ) :=
  fieldExpense d R P t (nearExpense d R t) (farExpense d R t)

theorem canonical_width (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hs : ShortMode b.side R p) (hP : 1 ≤ P) (hd : P^11 ≤ b.density)
    (hm : energy b.side p ≤ M) (hM : M ≤ P^2) (ht : 0 < τ) :
    spread b ψ p S ≤ 6*staticConstant*energy b.side p/b.density + τ*peak b.side p^2 + 4/τ *
      (2 * ((peak b.side p)⁻¹^2 * fullExpense b.density R P (energy b.side p) +
        peak b.side p^2 * motionExpense b.density R (energy b.side p)) /
          energy b.side p + radialExpense b.density R P M) := by
  obtain ⟨A⟩ := h.eigen.regular.frame
  have hd' := (one_le_pow₀ hP).trans hd
  exact A.force_width h hc hl hp hs hP hd hm hM ht (far_law b hs.pos)
    (A.near_cap h hl hd' hp hs) (A.far_cap h hl hd' hp hs)

end CoulombBEC
