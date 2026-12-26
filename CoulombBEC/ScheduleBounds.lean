module

public import CoulombBEC.PathTwist

/-!
# Uniformity over finite catalogues of tilts and schedules of any length
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I : Type} {b : Box} {m : ℕ+} {E s ρ ε : ℝ}
    {U : I → Torus b.N → ℝ} {D : I → ℝ}

structure TiltFamily (b : Box) (E : ℝ) (U : I → Torus b.N → ℝ) (D : I → ℝ) : Prop where
  smooth : ∀ i, BoxSmooth b.side (U i)
  floor : ∀ i, TestFloor b.side (E - D i) (pointEnergy b - realDir b.side (U i))

def TiltCost (b : Box) (E s ρ ε : ℝ) (m : ℕ+) (U : I → Torus b.N → ℝ) (D : I → ℝ) :=
  ∀ (n : ℕ) (f g : Sites b.N m → ℝ) (j : Fin (n+1) → I),
    (𝔼 x, bridgeChain (gridFree b.side s m) (gridWeight b E s ρ m) f g x *
      exp (pathDiff (fun i ↦ gridWave (U (j i)) m) x)) ≤
        exp ((∑ i : Fin n, s*(D (j i.castSucc)+ε))+ε) * rms f * rms g

theorem TiltFamily.cost [Finite I] (h : TiltFamily b E U D) (hl : 1 < b.side/2)
    (he : 0 < ε) : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop,
      TiltCost b E s ρ ε m U D := by
  have ht := eventually_all.mpr (fun i ↦
    (h.floor i).finite_step (h.smooth i) hl E he)
  have hu := eventually_all.mpr (fun i ↦ (h.smooth i).finite_free b.side_pos he)
  filter_upwards [ht,hu] with t hs ha
  filter_upwards [eventually_all.mpr hs] with r hr
  filter_upwards [eventually_all.mpr hr,eventually_all.mpr ha] with l hb hc
  intro n f g j
  refine bridge_exponent f g _ _ _ (fun i ↦ ?_) ?_
  · rw [← grid_step_twist]
    simpa only [sub_sub_cancel] using hb (j i.castSucc)
  · rw [← grid_free_twist]
    exact hc _

end CoulombBEC
