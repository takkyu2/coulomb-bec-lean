module

public import CoulombBEC.SpatialSteps

/-!
# Identifying the discrete action, including the small uniform part of the walk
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

def stepDrift (a : J → Site) (μ : J → ℝ) (κ : ℝ) (g : Site → ℝ) (x : Site) :=
  ∑ z, μ z * κ * (g x - g (a z))

def stepDiff (b : Box) (a : J → Site) (μ : J → ℝ) (w : Bool) (x t : Site) :=
  sampleMass b.side a μ 16 t *
    (rowCloud b.side w (x-t) - siteConv (rowCloud b.side w) (cloudPDF b.side 16) (x-t)) -
  sampleSum a μ (sampleDiff b.side 16 w t x)

theorem step_action (b : Box) (a : J → Site) (μ : J → ℝ) (κ : ℝ) (w : Bool) (x : Site) (y : J) :
    networkL (links b a μ κ) (fun z ↦ rowCloud b.side w (x-a z)) y =
    b.density * μ y * (stepDiff b a μ w x (a y) +
      stepDrift a μ κ (fun t ↦ rowCloud b.side w (x-t)) (a y)) := by
  simp only [networkL,links,stepDiff,sampleMass,sampleSum,sampleDiff,stepDrift,
    sum_mul,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun z _ ↦ by ring

theorem step_drift (m : SpatialRule b s a μ) (k : LightWalk b R κ) (w : Bool) (x t : Site) :
    stepDrift a μ κ (fun u ↦ rowCloud b.side w (x-u)) t ≤
      neutralMass 16 / (8*b.volume) := by
  refine le_trans ?_ k.error
  rw [← m.total,sum_mul,sum_mul]
  refine sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (mul_pos (m.pos z) k.pos).le
  linarith only [(abs_le.mp (rowCloud_bound m.rad1 w (x-t))).2,
    (abs_le.mp (rowCloud_bound m.rad1 w (x-a z))).1]

def stepLoss := 2 * dropHeight 16
def neutralGain (b : Box) := neutralMass 16 / (4*b.volume)

theorem stepLoss_pos : 0 < stepLoss := mul_pos (by norm_num) (dropHeight_pos (by norm_num))
theorem neutralGain_pos (b : Box) : 0 < neutralGain b :=
  div_pos (neutralMass_pos (by norm_num)) (mul_pos (by norm_num) b.vol_pos)

theorem step_drop (m : SpatialRule b s a μ) (k : LightWalk b R κ) (w : Bool) (x : Site) (y : J) :
    networkL (links b a μ κ) (fun z ↦ rowCloud b.side w (x-a z)) y ≤
      b.density * μ y * (stepLoss * reached b.side 18 (x-a y) - neutralGain b) := by
  have hr : 0 < (16:ℝ) := by norm_num
  have h := rowCloud_drop m.rad1 hr m.rad16 w (x-a y)
  rw [show (16:ℝ)+2 = 18 by norm_num,add_comm,← sub_le_iff_le_add] at h
  have hd := m.norm16 (a y)
  have hs := mul_le_mul_of_nonneg_left h (le_trans (by norm_num) hd.1)
  have he := mul_le_mul_of_nonneg_right hd.2 (mul_nonneg (dropHeight_pos hr).le
    (reached_nn b.side 18 (x-a y)))
  have hn := mul_le_mul_of_nonneg_right hd.1 (div_pos (neutralMass_pos hr) b.vol_pos).le
  have hf := (abs_le.mp (m.long w (a y) x)).1
  have hu := step_drift m k w x (a y)
  rw [step_action]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos b.density_pos (m.pos y)).le
  unfold stepDiff stepLoss neutralGain
  have h8 : neutralMass 16/(8*b.volume) = (neutralMass 16/b.volume)/8 := by ring
  have h4 : neutralMass 16/(4*b.volume) = (neutralMass 16/b.volume)/4 := by ring
  rw [h8] at hf hu
  rw [h4]
  linarith only [hs,he,hn,hf,hu]

end CoulombBEC
