module

public import CoulombBEC.TubeFactors
public import CoulombBEC.CenterDecay

/-!
# Estimates at the true terminals before accounting for displacements of marked labels
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ T : ℝ}

def monoWeight (ℓ : ℝ) (x : Site) := 1 / (1 + siteRadius ℓ x)
def neutralWeight (ℓ : ℝ) (x : Site) := 1 / (1 + siteRadius ℓ x)^3

theorem monoWeight_pos (b : Box) (x : Site) : 0 < monoWeight b.side x := by
  have := radius_nn b.side_pos x
  unfold monoWeight
  positivity

theorem neutralWeight_pos (b : Box) (x : Site) : 0 < neutralWeight b.side x := by
  have := radius_nn b.side_pos x
  unfold neutralWeight
  positivity

namespace PathGrid

variable {j : PathGrid b τ} {a c o p : j.Vertex}

def gap (j : PathGrid b τ) (o p : j.Vertex) := meshSite (o-p)
def within (j : PathGrid b τ) (T : ℝ) (a o : j.Vertex) :=
  siteRadius b.side (j.gap a o) ≤ T

theorem within.flip (ha : j.within T a o) : j.within T o a := by
  unfold within gap at *
  rw [map_sub,radius_flip,← map_sub]
  exact ha

theorem center_atom (j : PathGrid b τ) (hl : 1 < b.side/2) (o p : j.Vertex) :
    |j.center (o-p)| ≤ sourcePrice * monoWeight b.side (j.gap o p) := by
  rw [monoWeight,← mul_div_assoc,mul_one]
  exact center_decay hl _

theorem within.step (ha : j.within T a o) (hl : 1 < b.side/2) (ht : 1 ≤ T) (p : j.Vertex) :
    |j.center (a-p)-j.center (o-p)| ≤ diffPrice T * rayWeight b.side (j.gap o p) := by
  have he := Reference.step hl ht (j.gap o p) (y:=j.gap a o) ha
  have hx : j.gap o p + j.gap a o = j.gap a p := by unfold gap; rw [← map_add]; congr 1; abel
  rw [hx] at he
  rw [rayWeight,← mul_div_assoc,mul_one]
  exact he

theorem within.mixed (ha : j.within T a o) (hc : j.within T c p)
    (hl : 1 < b.side/2) (ht : 1 ≤ T) :
    |j.center (a-c) - j.center (a-p) - j.center (c-o) + j.center (o-p)| ≤
      pairPrice T * neutralWeight b.side (j.gap o p) := by
  have he := Reference.mixed hl ht (j.gap o p) (y:=j.gap p c) (z:=j.gap a o) hc.flip ha
  have hx : j.gap o p + j.gap a o = j.gap a p := by unfold gap; rw [← map_add]; congr 1; abel
  have hy (k : j.Vertex) : j.gap k p + j.gap p c = j.gap k c := by
    unfold gap; rw [← map_add]; congr 1; abel
  rw [hx,hy,hy] at he
  have hr (x y z : ℝ) : x-y+z=x-(y-z) := by ring
  rw [neutralWeight,← mul_div_assoc,mul_one,j.center_symm c o,hr]
  exact he

end PathGrid

end CoulombBEC
