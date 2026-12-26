module

public import CoulombBEC.BarrierBound
public import CoulombBEC.SelectedLabels

/-!
# Uniform variational gain on an arbitrary nonempty set of separated regions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant
variable {i j : Fin b.N} {X : Torus b.N}
variable {f : J → ℝ} {κ : ℝ}
variable {t : Finset Site} {p : Pricing}
variable {E : ℝ}

def regionalGain (p : Pricing) (b : Box) (R : ℝ) (t : Finset Site) (X : Torus b.N) :=
  sourceStrength R * b.density * (t.card:ℝ) - p.T * regionCount b R t X

theorem regional_cont (p : Pricing) (hr : 0 < R) (hl : R < b.side/2) (t : Finset Site) :
    Continuous (regionalGain p b R t) :=
  continuous_const.sub (continuous_const.mul ((region_smooth hr hl t).cont b.side_pos))

theorem sampled_floor [DecidableEq J] (m : SpatialRule b p.s a μ)
    (k : LightWalk b R κ) (hp : OuterScale p R) (hb : Bottom b E) (hd : 1 ≤ b.density)
    (hl : R < b.side/2) (ht : Spaced b.side R t) (hn : t.Nonempty) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) - regionalGain p b R t) := by
  have h8 : 8 ≤ R := by linarith only [hp.size]
  have hr : 0 < R := by linarith only [hp.size]
  have hf := m.source_nn hr t
  have hm := m.source_cap ht h8
  have n := m.taps k p.unit p.rate (p.rate_le.trans hd) p.load hf (m.source_pos hr hn)
  have hu := green_kernel zero_lt_one m.rad1
  have he := n.network_floor (b:=b) (W:=closePair b p.s) (Y:=localWall b R t)
    (Z:=fun X ↦ transportGain b μ (nodeAt (links b a μ κ) (cellSource b a μ R t)
      (intensity b p.s p.u p.δ) (unitOrbit b a μ) X))
    (T:=p.T) hb hd linkBudget_pos p.cost.le (fun _ _ _ ↦ reached_nn ..)
    (trialList m.rad2 a) hu (greenKernel_even b.side_pos zero_lt_one)
    p.unit (L:=p.L)
    (fun X i ↦ (mul_le_mul_of_nonneg_left (intensity_le p.unit p.rate X i)
      (moveFactor_pos p.L).le).trans p.move)
    (intensity_low p.short p.unit p.rate)
    (intensity_cost p.short (p.small.trans m.rad1) p.rate p.gradient p.u)
    p.fees (m.step_cloud k hm hf)
    (fun X ↦ step_rows m k hm (n.net X) p.bound p.loss p.moved)
    (m.first_gain p.gain p.rounding) (m.second_gain p.rounding)
    (source_cut ht h8 a μ) (fun _ ↦ shade_nn ..)
    (barrier_bound m k ht h8) (cutoff_at_label m ht h8)
    ((region_smooth hr hl t).cont b.side_pos)
    (fun X ↦ hp.covers b (fun y ↦ (m.pos y).le) (fun y ↦ ((n.net X).strict y).1.le))
    le_rfl p.tax_nn
  refine he.mono_ae b.side_pos (hu.integrable.sub (cont_int (regional_cont p hr hl t))) ?_
  exact Eventually.of_forall fun _ ↦ sub_le_sub le_rfl (sub_le_sub (m.source_lower hr t) le_rfl)

theorem Bottom.regional (hb : Bottom b E) (hp : OuterScale p R) (hd : 1 ≤ b.density)
    (hl : R < b.side/2) (ht : Spaced b.side R t) (hn : t.Nonempty) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) - regionalGain p b R t) := by
  classical
  obtain ⟨c,μ,m⟩ := spatial_rule p.short p.small (hp.size.trans_lt hl)
  obtain ⟨κ,k⟩ := light_walk b (R:=R) (by linarith only [hp.size])
  exact sampled_floor m k hp hb hd hl ht hn

end CoulombBEC
