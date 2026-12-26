module

public import CoulombBEC.IsolatedMarks

/-!
# Neutral signed samples supported in the flat part of the moving orbitals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

structure CloudDipoles (b : Box) (z : Q → Site) (a : J → Site) (μ : J → ℝ)
    (e : Q → J → ℝ) : Prop where
  apart : ApartSites b.side z
  neutral : ∀ q, ∑ y, e q y = 0
  localize : ∀ q y, e q y ≠ 0 → AtPocket b.side (a y) (z q)
  mass : ∀ q, ∑ y, |e q y| ≤ 2
  cap : ∀ q y, |e q y| ≤ μ y * cloudHeight 1 / 2

structure ProbeTilt (b : Box) (u : Q → Torus b.N → ℝ) : Prop where
  smooth : ∀ q, BoxSmooth b.side (u q)
  small : ∀ q X, |u q X| ≤ 1

def dipoleFrac (μ : J → ℝ) (e : Q → J → ℝ) (q : Q) (y : J) :=
  e q y / (μ y * cloudHeight 1)

def gateTilt (b : Box) (z : Q → Site) (u : Q → Torus b.N → ℝ)
    (i : Fin b.N) (q : Q) (X : Torus b.N) := pocketGate b (z q) i X * u q X

def signedShift (b : Box) (z : Q → Site) (μ : J → ℝ) (e : Q → J → ℝ)
    (u : Q → Torus b.N → ℝ) (i : Fin b.N) (y : J) (X : Torus b.N) :=
  ∑ q, gateTilt b z u i q X * dipoleFrac μ e q y

def dipoleLaw (b : Box) (z : Q → Site) (a : J → Site) (μ : J → ℝ)
    (e : Q → J → ℝ) (u : Q → Torus b.N → ℝ) (i : Fin b.N) (X : Torus b.N) (y : J) :=
  unitOrbit b a μ X i y * Real.sqrt (1 - signedShift b z μ e u i y X)

def dipoleCoeff (b : Box) (z : Q → Site) (a : J → Site) (μ : J → ℝ)
    (u : Q → Torus b.N → ℝ) (X : Torus b.N) (i : Fin b.N) (q : Q) :=
  pocketMark b (z q) i X ^ 2 * u q X / sampleMass b.side a μ 1 (site X i)

omit [Fintype Q] in
theorem gateTilt_smooth (hu : ProbeTilt b u) (hl : 1 < b.side/2) (z : Q → Site)
    (i : Fin b.N) (q : Q) : BoxSmooth b.side (gateTilt b z u i q) :=
  (pocketGate_smooth hl (z q) i).mul (hu.smooth q)

omit [Fintype Q] in
theorem gateTilt_off {X : Torus b.N} {i : Fin b.N} {q : Q}
    (hx : ¬ AtPocket b.side (site X i) (z q)) : gateTilt b z u i q X = 0 := by
  rw [gateTilt,pocketGate_off hx,zero_mul]

omit [Fintype Q] in
theorem gateTilt_small (hu : ProbeTilt b u) (z : Q → Site) (i : Fin b.N)
    (q : Q) (X : Torus b.N) : |gateTilt b z u i q X| ≤ 1 := by
  rw [gateTilt,abs_mul,abs_of_nonneg (show 0 ≤ pocketGate b (z q) i X from unitCore.nonneg)]
  exact (mul_le_of_le_one_left (abs_nonneg _) unitCore.le_one).trans (hu.small q X)

omit [Fintype J] in
theorem signedShift_smooth (hu : ProbeTilt b u) (hl : 1 < b.side/2) (z : Q → Site)
    (μ : J → ℝ) (e : Q → J → ℝ) (i : Fin b.N) (y : J) :
    BoxSmooth b.side (signedShift b z μ e u i y) :=
  BoxSmooth.finSum (s:=univ) (fun q _ ↦
    (gateTilt_smooth hu hl z i q).mul (BoxSmooth.const _ (dipoleFrac μ e q y)))

namespace CloudDipoles
variable (h : CloudDipoles b z a μ e) (m : SpatialRule b s a μ)
include h m

omit [Fintype Q] in
theorem frac (q : Q) (y : J) : |dipoleFrac μ e q y| ≤ 1/2 := by
  have hp := mul_pos (m.pos y) (cloudHeight_pos zero_lt_one)
  rw [dipoleFrac,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [h.cap q y]

theorem shift (hu : ProbeTilt b u) (i : Fin b.N) (y : J) (X : Torus b.N) :
    |signedShift b z μ e u i y X| ≤ 1/2 := by
  unfold signedShift
  by_cases he : ∃ q, AtPocket b.side (site X i) (z q)
  · obtain ⟨q,hq⟩ := he
    rw [h.apart.take b.side_pos hq (fun r hr ↦ by rw [gateTilt_off hr,zero_mul]),abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gateTilt_small hu z i q X)).trans
      (h.frac m q y)
  push Not at he
  simp [fun q ↦ gateTilt_off (u:=u) (he q)]

theorem positive (hu : ProbeTilt b u) (i : Fin b.N) (y : J) (X : Torus b.N) :
    0 < 1 - signedShift b z μ e u i y X := by
  linarith only [(abs_le.mp (h.shift m hu i y X)).2]

theorem smooth (hu : ProbeTilt b u) (i : Fin b.N) (y : J) :
    BoxSmooth b.side (fun X ↦ dipoleLaw b z a μ e u i X y) :=
  (m.orbit_smooth i y).mul (((BoxSmooth.const b.side 1).sub
    (signedShift_smooth hu m.rad1 z μ e i y)).sqrt (h.positive m hu i y))

end CloudDipoles

end CoulombBEC
