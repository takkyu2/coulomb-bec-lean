module

public import CoulombBEC.MarkedInteraction

/-!
# Two-sided control of a neutral pair with the singularity charged only at contact
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ} {a c o p : j.Vertex}

def touch (j : PathGrid b τ) (T : ℝ) (o p : j.Vertex) := flag (j.within (2+2*T) o p)

def edgeFloor (j : PathGrid b τ) (T : ℝ) (o p u v : j.Vertex) :=
  j.edgePrice T o p u v + j.touch T o p * defectHeight

theorem within.touch (ha : j.within T a o) (hc : j.within T c p) (he : j.within 2 a c) :
    j.within (2+2*T) o p := by
  have hu := ha.flip
  change siteRadius b.side (j.gap o a) ≤ T at hu
  change siteRadius b.side (j.gap c p) ≤ T at hc
  change siteRadius b.side (j.gap a c) ≤ 2 at he
  have hx : j.gap o p = j.gap o a + j.gap a c + j.gap c p := by
    simp only [gap,map_sub]
    abel
  unfold within
  rw [hx]
  refine (siteRadius_add b.side_pos _ _).trans ?_
  linarith only [hu,hc,he,siteRadius_add b.side_pos (j.gap o a) (j.gap a c)]

theorem within.excess (ha : j.within T a o) (hc : j.within T c p) (hl : 1 < b.side/2)
    (hr : 0 < j.cap) (hu : j.cap ≤ 1) :
    -(j.touch T o p * defectHeight) ≤ j.excessAt c a ∧
      j.excessAt c a ≤ j.touch T o p * defectHeight + j.touch T o p * |j.rhoGreen (a-c)| := by
  by_cases h : j.within (2+2*T) o p
  · rw [PathGrid.touch,flag_yes h,one_mul,one_mul]
    have hv : 0 ≤ j.rhoCore (a-c) := cappedCore_nn b.side_pos _ _
    have hb := (abs_le.mp (j.defect_bound hl c a)).1
    refine ⟨by linarith only [hb,hv],?_⟩
    have hh := (abs_le.mp (center_bounds hl (meshSite (a-c)))).1
    have hp := regularGreenCost_pos 1
    unfold excessAt defectHeight center
    linarith only [hh,hp,le_abs_self (j.rhoGreen (a-c))]
  have hn : 2 < siteRadius b.side (meshSite (a-c)) :=
    lt_of_not_ge (fun hh ↦ h (ha.touch hc hh))
  rw [PathGrid.touch,flag_no h,excessAt,rhoGreen,center,center_far hl hr hu hn]
  simp

theorem within.pair (ha : j.within T a o) (hc : j.within T c p) (hl : 1 < b.side/2)
    (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1) (u v : j.Vertex) :
    -j.edgeFloor T o p u v ≤ j.dipole a c u v ∧
      j.dipole a c u v ≤ j.edgeFloor T o p u v +
        j.touch T o p * |j.rhoGreen (a-c)| := by
  have hh := abs_le.mp (ha.marked hc hl ht u v)
  have he := ha.excess hc hl hr hu
  unfold excessAt at he
  unfold dipole edgeFloor
  constructor <;> linarith only [hh.1,hh.2,he.1,he.2]

theorem edgeFloor_nn (j : PathGrid b τ) (hl : 1 < b.side/2) (ht : 1 ≤ T)
    (o p u v : j.Vertex) : 0 ≤ j.edgeFloor T o p u v := by
  have he (a : j.Vertex) : j.within T a a := by
    unfold within gap
    rw [sub_self,map_zero,siteRadius_zero]
    linarith
  exact add_nonneg ((abs_nonneg _).trans ((he o).marked (he p) hl ht u v))
    (mul_nonneg (flag_nn _) defectHeight_pos.le)

end PathGrid

end CoulombBEC
