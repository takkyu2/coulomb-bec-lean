module

public import CoulombBEC.MaskedWeights

/-!
# Balanced displacement of a close pair with the phase taken at the first endpoint
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def flowUnit (b : Box) : ℂ := Complex.I * (pairFactor b : ℂ) / 32

def flowPart (b : Box) (δ ε : ℝ) (p : Wave) (i j : Fin b.N) (a : Three) :=
  (flowUnit b • ((character (kick i p) : FieldFn b.N) *
    complexifyField (driftProfile b.side δ ε p i j a))) *
    complexifyField (gate b.side (ε/2) i j)

def closeFlow (b : Box) (δ ε : ℝ) (p : Wave) (e : Fin b.N × Fin b.N) :=
  opposite e.1 e.2 (flowPart b δ ε p e.1 e.2)

def flowConstant := (2:ℝ)^4 * (1/32 * (2^4 * (3^4 * driftBudget 4)) * maskBudget 4) + 1

def flowScale (b : Box) (p : Wave) := 6 * (flowConstant * pairFactor b * energy b.side p)

theorem flowConstant_pos : 0 < flowConstant := by
  have := driftBudget_nn 4
  have := maskBudget_nn 4
  unfold flowConstant
  positivity

theorem flowScale_pos (b : Box) (hp : p ≠ 0) : 0 < flowScale b p := by
  have := flowConstant_pos
  have := pairFactor_pos b
  have := energy_pos b.side_pos hp
  unfold flowScale
  positivity

theorem norm_flowUnit (b : Box) : ‖flowUnit b‖ = pairFactor b / 32 := by
  rw [flowUnit,norm_div,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_of_nonneg (pairFactor_pos _).le,one_mul]
  norm_num

namespace SmallBand
variable (h : SmallBand b.side δ ε p)
include h

theorem part_smooth (i j : Fin b.N) (a : Three) : BoxSmooth b.side (flowPart b δ ε p i j a) :=
  (((BoxSmooth.phase b.side (kick i p)).mul (h.drift_smooth p i j a).cplx).scale _).mul
    (gate_smooth b.side_pos (half_pos h.small) i j).cplx

theorem flow_smooth (e : Fin b.N × Fin b.N) (a : Axis b.N) :
    BoxSmooth b.side (closeFlow b δ ε p e a) := (h.part_smooth _ _ _).scale _

theorem flow_off (X : Torus b.N) (e : Fin b.N × Fin b.N)
    (he : e ∈ pairSet b.N) (hx : e ∉ nearSet b.side (ε/2) δ X) (a : Axis b.N) :
    closeFlow b δ ε p e a =ᶠ[𝓝 X] 0 := by
  classical
  obtain ⟨i,j⟩ := e
  by_cases hr : sep b.side i j X ∈ Set.Icc (ε/2) δ
  · have hm : 1 < isolation b.side (ε/2) i j X :=
      lt_of_not_ge fun ha ↦ hx (mem_filter.mpr ⟨he,⟨b.side_pos,half_pos h.small,
        (mem_filter.mp he).2,hr.1,hr.2.trans h.inside,ha⟩,hr.2⟩)
    filter_upwards [gate_off b.side_pos (half_pos h.small) hm] with Y hy
    simp [closeFlow,opposite,flowPart,complexifyField,hy]
  filter_upwards [h.drift_off hr p a.2] with Y hy
  simp [closeFlow,opposite,flowPart,complexifyField,hy]

end SmallBand

end CoulombBEC
