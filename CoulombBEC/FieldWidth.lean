module

public import CoulombBEC.ShellLimit

/-!
# Finite-box spectral width from a scalar and transport field in position space
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {R M P τ : ℝ} {p : Wave} {S : Set (Amp b.N)}
  {J : TransportFamily b} {U V : VectorWave b.N}

namespace WaveFrame

variable (A : WaveFrame b.side ψ)

theorem field_width (h : Ground b ψ) (hc : Complete b S) (hl : 1 ≤ b.side)
    (hp : p ≠ 0) (hr : 0 < R) (hs : R < b.side/2)
    (hP : 1 ≤ P) (hd : P^11 ≤ b.density)
    (hm : energy b.side p ≤ M) (hM : M ≤ P^2) (ht : 0 < τ)
    (hj : J.Valid R p) (hU : FiniteField U) (hV : FiniteField V)
    (hu : ∀ {z : Amp b.N}, Eigen b (form b.side z) z → ∀ B : WaveFrame b.side z,
      Tendsto (A.shellPair B J p) (𝓝[>] 0) (𝓝 (A.fluxFunctional B U)))
    (hv : ∀ {z : Amp b.N}, Eigen b (form b.side z) z → ∀ B : WaveFrame b.side z,
      Tendsto (A.transportPair B J) (𝓝[>] 0) (𝓝 (A.fluxFunctional B V))) :
    spread b ψ p S ≤ 6 * staticConstant * energy b.side p / b.density +
      τ * peak b.side p ^ 2 + 4 / τ *
        (2 * ((peak b.side p)⁻¹^2 * fieldMass U + peak b.side p^2 * fieldMass V) /
          (b.N * energy b.side p) + radialExpense b.density R P M) := by
  let B (i : S) := Classical.choice (hc.1.eigen i).regular.frame
  exact corrected_spread h hc hl hp hr hs hP hd hm hM ht
    (A.bessel h hc.1 B hU) (A.bessel h hc.1 B hV) fun i ↦
      A.source_eq (B i) J h (hc.1.eigen i) hr hs hj
        (hu (hc.1.eigen i) (B i)) (hv (hc.1.eigen i) (B i))

end WaveFrame

end CoulombBEC
