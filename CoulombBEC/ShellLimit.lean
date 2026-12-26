module

public import CoulombBEC.ShellIdentity

/-!
# Passage to point charges for an entire family of moving transport fields
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ z : Amp b.N} {R : ℝ} {p : Wave}

structure TransportFamily (b : Box) where
  v : ℝ → StrainJet b.side b.N
  T : ℝ → VectorWave b.N
  Q : ℝ → VectorWave b.N
  F : ℝ → VectorWave b.N
  D : ℝ → VectorWave b.N

def TransportFamily.Valid (J : TransportFamily b) (R : ℝ) (p : Wave) :=
  UniformJet J.v ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), AnnularJet b R ε p (J.v ε) (J.T ε) (J.Q ε) (J.F ε) (J.D ε)

namespace WaveFrame
variable (A : WaveFrame b.side ψ) (B : WaveFrame b.side z) (J : TransportFamily b)

def shellPair (p : Wave) (ε : ℝ) := A.fluxFunctional B
  (A.remainderField (J.v ε) (J.T ε) (J.Q ε) (J.F ε) (J.D ε) p)

def transportPair (ε : ℝ) := A.fluxFunctional B (A.transportVector (J.v ε))

theorem corrected_limit (h : Ground b ψ) (hz : Eigen b (form b.side z) z)
    (hr : 0 < R) (hs : R < b.side/2) (hj : J.Valid R p) :
    Tendsto (fun ε ↦ A.shellPair B J p ε + (gap b ψ z:ℂ)^2 * A.transportPair B J ε)
      (𝓝[>] 0) (𝓝 (radialSource b R p ψ z:ℂ)) := by
  have hm := (A.change_limit B hr hs h.eigen.regular hz.regular p).add
    (A.transport_vanish B h.eigen.regular hz.regular hj.1 (gap b ψ z))
  rw [add_zero] at hm
  refine hm.congr' ?_
  filter_upwards [small_condition b hr hs,hj.2] with ε he hε
  exact (A.corrected_identity B _ _ _ _ _ h hz hr hs he.1 he.2.2 hε).symm

theorem source_eq (h : Ground b ψ) (hz : Eigen b (form b.side z) z)
    (hr : 0 < R) (hs : R < b.side/2) (hj : J.Valid R p)
    {U V : VectorWave b.N}
    (hu : Tendsto (A.shellPair B J p) (𝓝[>] 0) (𝓝 (A.fluxFunctional B U)))
    (hv : Tendsto (A.transportPair B J) (𝓝[>] 0) (𝓝 (A.fluxFunctional B V))) :
    radialSource b R p ψ z = (A.fluxFunctional B U).re + gap b ψ z^2*(A.fluxFunctional B V).re := by
  have he := tendsto_nhds_unique (A.corrected_limit B J h hz hr hs hj)
    (hu.add (hv.const_mul ((gap b ψ z:ℂ)^2)))
  simpa only [Complex.ofReal_re,Complex.add_re,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    using congrArg Complex.re he

end WaveFrame

end CoulombBEC
