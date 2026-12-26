module

public import CoulombBEC.FaceSlack
public import CoulombBEC.TrackedSites

/-!
# Common conditions for transferring any two observation profiles on a fixed grid
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

variable {g : Gate} {K : ℝ} {n : ℕ} [NeZero n] {f : Amp b.N}

structure Usable (j : PathGrid b τ) (E : ℝ) (g : Gate) (K : ℝ) (n : ℕ) [NeZero n] : Prop
    extends j.Qualified E g n where
  scaleK : 1 ≤ K
  high : coverScale g ≤ K
  small : b.side/j.m.val ≤ 1
  arrival : rms (j.arrival E) ≤ 2
  exactGrid : j.Fine 0

theorem usable (h : Ground b f) (hf : RealWave F f) (hg : g.Calibrated b τ n)
    (hK : 1 ≤ K) (hk : coverScale g ≤ K) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.Usable (form b.side f) g K n := by
  filter_upwards [h.qualified hf hg,
    (grid_space b τ (form b.side f) F).eventually (meshRadius_small b.side b.side_pos),
    arrival_l2 hg.time hg.short,grid_fine b _ F hg.usable.side hg.time 0] with j hj hm ha hs
  exact ⟨hj,hK,hk,le_trans hm (by norm_num),ha,hs⟩

namespace Usable

variable (h : j.Usable E g K n)

include h

theorem valid : j.Valid E := h.light.valid
theorem time : 0 < τ := h.scale.time
theorem density : 1 ≤ b.density := h.scale.funds.large
theorem side : 1 < b.side/2 := h.scale.usable.side
theorem pos : 0 ≤ K := zero_le_one.trans h.scaleK
theorem last (z : Site) : j.Face g K z (j.coverWeight g z) := last_face h.small h.scaleK h.high z
theorem ceiled : 0 ≤ ceiling g K := ceiling_nn _ h.pos

end Usable

end PathGrid

end CoulombBEC
