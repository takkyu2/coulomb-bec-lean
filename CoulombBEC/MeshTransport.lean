module

public import CoulombBEC.MeshOrbit
public import CoulombBEC.StepMultiplier
public import CoulombBEC.ParticleModel

/-!
# One-coordinate translations before and after rounding
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {m : ℕ+} {N : ℕ}

theorem flow_eq (Y : Sites N m) (i : Fin N) (r : Cell m.val) :
    Turn.flow Y i r = Y + Pi.single i r := by
  funext k
  by_cases h : k = i
  · subst k
    simp [Turn.flow,Turn.change]
  simp [Turn.flow,Turn.change,h]

theorem place_config (i : Fin N) (r : Cell m.val) :
    meshConfig (Pi.single i r) = place i (meshSite r) := by
  funext a
  change meshSite ((Pi.single i r : Sites N m) a.1) a.2 = _
  by_cases h : a.1 = i
  · simp [place,h]
  simp [place,h]

theorem mesh_at (g : Sites N m → ℝ) (X : Torus N) (Y : Sites N m)
    (hx : meshLabels m.val X = 0) : meshLift g (X+meshConfig Y) = (g Y:ℂ) := by
  change (g (meshLabels _ (X+meshConfig Y)):ℂ) = _
  rw [meshLabels_add,hx,zero_add]

theorem mesh_step (g : Sites N m → ℝ) (X : Torus N) (i : Fin N) (r : Cell m.val) :
    increment i (meshSite r) (meshLift g) X =
      -(Turn.diff g (meshLabels m.val X) i r : ℝ) := by
  rw [increment,translateAt,← place_config i r]
  change (g (meshLabels _ (X+meshConfig (Pi.single i r))):ℂ) - (g (meshLabels _ X):ℂ) = _
  rw [meshLabels_add,Turn.diff,flow_eq]
  push_cast
  ring

theorem point_change (Y : Sites N m) (q : Turn.Move N (Cell m.val)) :
    meshConfig (Turn.change Y q) = meshConfig Y + place q.1 (meshSite (q.2 - Y q.1)) := by
  rw [← place_config,← map_add,← flow_eq]
  simp [Turn.flow,Turn.change]

theorem point_common (Y : Sites N m) (x : Cell m.val) :
    meshConfig (Y+fun _ ↦ x) = meshConfig Y + together (meshSite x) := by rw [map_add]; rfl

end Walk

end CoulombBEC
