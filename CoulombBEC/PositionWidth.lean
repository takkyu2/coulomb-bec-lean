module

public import CoulombBEC.WeakField
public import CoulombBEC.FluxCurl
public import CoulombBEC.FieldWidth

/-!
# A pointwise coordinate criterion, independent of all test eigenvectors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {R M P τ : ℝ} {p : Wave}
    {S : Set (Amp b.N)} {J : TransportFamily b} {U V : VectorWave b.N}

namespace WaveFrame
variable (A : WaveFrame b.side ψ)

def correctedField (J : TransportFamily b) (K : ℝ → SkewJet b.side b.N) (p : Wave) (ε : ℝ) :=
  A.remainderField (J.v ε) (J.T ε) (J.Q ε) (J.F ε) (J.D ε) p - A.curlField (K ε)

theorem position_width (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hr : 0 < R) (hs : R < b.side/2)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density)
    (hm : energy b.side p ≤ M) (hM : M ≤ P^2) (ht : 0 < τ)
    (hj : J.Valid R p) (hU : FiniteField U) (hV : FiniteField V)
    (K : ℝ → SkewJet b.side b.N)
    (hu : ∀ a, Tame b.side A.val (fun ε ↦ A.correctedField J K p ε a) (U a))
    (hv : ∀ a, Tame b.side A.val (fun ε ↦ A.transportVector (J.v ε) a) (V a)) :
    spread b ψ p S ≤ 6 * staticConstant * energy b.side p / b.density +
      τ * peak b.side p ^ 2 + 4 / τ *
        (2 * ((peak b.side p)⁻¹^2 * fieldMass U + peak b.side p^2 * fieldMass V) /
          (b.N * energy b.side p) + radialExpense b.density R P M) := by
  refine A.field_width h hc hl hp hr hs hP hd hm hM ht hj hU hV ?_ ?_
  · intro z hz B
    refine (A.tame_flux B h hz.1 (U := A.correctedField J K p) hu).congr' ?_
    filter_upwards [hj.2] with ε hε
    rw [correctedField,A.functional_sub B h hz.1 (A.remainder_finite _ _ _ _ _ h hε)
      (A.curl_finite (K ε)),A.curl_zero B _ h hz.1,sub_zero]
    rfl
  intro z hz B
  exact A.tame_flux B h hz.1 (U := fun ε ↦ A.transportVector (J.v ε)) hv

end WaveFrame

end CoulombBEC
