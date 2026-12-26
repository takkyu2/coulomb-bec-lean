module

public import CoulombBEC.MeshVolume

/-!
# The difference between a point source and its smooth replacement is strictly local
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ M B : ℝ} {j : PathGrid b τ}

def defectHeight := 1 + regularGreenCost 1 + (cloudConstant 0 + offsetSize)
def corePrice (B : ℝ) := 2 + defectHeight * windowFactor B

theorem defectHeight_pos : 0 < defectHeight := by
  have := regularGreenCost_pos 1
  have := cloudConstant_pos 0
  have := offsetSize_pos
  unfold defectHeight
  positivity

theorem corePrice_pos (B : ℝ) : 0 < corePrice B :=
  add_pos zero_lt_two (mul_pos defectHeight_pos (windowFactor_pos _))

def PathGrid.center (j : PathGrid b τ) (a : j.Vertex) := centerKernel b (meshSite a)
def PathGrid.excessAt (j : PathGrid b τ) (x a : j.Vertex) :=
  j.rhoGreen (a-x) - j.center (a-x)

theorem PathGrid.defect_bound (j : PathGrid b τ) (hl : 1 < b.side/2) (x a : j.Vertex) :
    |j.excessAt x a - j.rhoCore (a-x)| ≤ defectHeight := by
  have hu := (le_abs_self _).trans (cappedGreen_bound hl j.cap (meshSite (a-x)))
  have hd := cappedGreen_floor hl j.cap (meshSite (a-x))
  have hh := abs_le.mp (center_bounds hl (meshSite (a-x)))
  unfold excessAt rhoGreen center rhoCore defectHeight
  rw [abs_le]
  constructor <;> linarith only [hu,hd,hh.1,hh.2]

theorem PathGrid.Fine.core_bound (h : j.Fine M) (hs : j.Sized B) (hb : 0 < B)
    (hl : 1 < b.side/2) (x : j.Vertex) :
    WindowNorm j B (j.excessAt x) (corePrice B) := by
  have hc : WindowNorm j B (fun a ↦ j.rhoCore (a-x)) 2 := by
    refine ⟨zero_le_two,?_,fun a _ ↦ (by norm_num : -(2:ℝ) ≤ 0).trans
      (cappedCore_nn b.side_pos _ _)⟩
    refine SpatialBound.dominated (j:=j) (h.2.2 x) fun a ↦ ?_
    have hp : 0 ≤ j.rhoCore (a-x) := cappedCore_nn b.side_pos _ _
    unfold trimPotential
    split <;> simp [abs_of_nonneg hp,hp]
  have hf := hs.bounded hb defectHeight_pos.le
    (G:=fun a ↦ j.excessAt x a - j.rhoCore (a-x)) (fun a _ ↦ j.defect_bound hl x a)
  have he (a) : j.rhoCore (a-x) + (j.excessAt x a - j.rhoCore (a-x)) = j.excessAt x a := by ring
  simpa only [he,corePrice] using hc.add hf

end CoulombBEC
