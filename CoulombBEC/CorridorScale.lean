module

public import CoulombBEC.RouteRejection

/-!
# Fixing the spatial separation and the redraw tube before the volume and density
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Gate

variable {n : ℕ} [NeZero n] {b : Box} {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point}

def pitch (g : Gate) := 10*g.radius
def tube (g : Gate) := 128*(20*g.pitch)

theorem pitch_large (g : Gate) : 1 ≤ g.pitch := by unfold pitch; linarith only [g.radius_floor]
theorem tube_large (g : Gate) : 1 ≤ g.tube := by unfold tube; linarith only [g.pitch_large]

structure Grid (g : Gate) (b : Box) (n : ℕ) : Prop where
  low : g.pitch ≤ b.side/n
  high : b.side/n ≤ 2*g.pitch

variable {a c : Cell n}

omit [NeZero n] in
theorem Grid.floor (h : g.Grid b n) : 2*g.radius < b.side/n := by
  have hh := h.low
  unfold pitch at hh
  linarith only [hh,g.radius_pos]

omit [NeZero n] in
theorem Grid.one (h : g.Grid b n) : 1 ≤ b.side/n := g.pitch_large.trans h.low

theorem Grid.apart (h : g.Grid b n) (he : a ≠ c) :
    2*g.radius < siteRadius b.side (meshSite a - meshSite c) :=
  h.floor.trans_le (cell_apart b.side_pos (zero_le_one.trans h.one) le_rfl he)

theorem Grid.unique (h : g.Grid b n) {z : Site}
    (ha : siteRadius b.side (z-meshSite a) ≤ g.radius)
    (hc : siteRadius b.side (z-meshSite c) ≤ g.radius) : a = c := by
  by_contra hn
  have hh := radius_chain b.side_pos (meshSite a) (meshSite c) z
  rw [radius_flip _ _ z] at hh
  linarith only [hh,ha,hc,h.apart hn]

theorem Grid.same (h : g.Grid b n) {i : Fin b.N}
    (ha : i ∈ j.binAt Y g.radius (meshSite a)) (hc : i ∈ j.binAt Y g.radius (meshSite c)) :
    a = c := h.unique (PathGrid.in_bin.mp ha) (PathGrid.in_bin.mp hc)

theorem covers {v : j.Vertex} {z : Site}
    (h : siteRadius b.side (meshSite v - z) ≤ g.radius) :
    j.Covers v z g.tube g.tube := by
  unfold PathGrid.Covers tube pitch
  linarith only [h,g.radius_pos]

theorem Grid.step (h : g.Grid b n) {v w : j.Vertex}
    (ha : siteRadius b.side (meshSite v - meshSite a) ≤ g.radius)
    (hc : siteRadius b.side (meshSite w - meshSite c) ≤ g.radius)
    (he : ∀ i, axisGap (a i) (c i) ≤ 4) :
    j.within (g.tube/128-1/128) v w := by
  have hb := upper_cell b.side_pos h.high (by norm_num : (0:ℝ) ≤ 4)
    (a:=a) (c:=c) (fun i ↦ by exact_mod_cast he i)
  have hu := radius_chain b.side_pos (meshSite v) (meshSite w) (meshSite a)
  have ht := radius_chain b.side_pos (meshSite a) (meshSite w) (meshSite c)
  rw [radius_flip _ (meshSite c) (meshSite w)] at ht
  rw [PathGrid.within,PathGrid.gap,map_sub,tube]
  unfold pitch at hb ⊢
  linarith only [ha,hc,hu,ht,hb,g.radius_floor]

end Gate

end CoulombBEC
