module

public import CoulombBEC.FiniteWindow
public import CoulombBEC.Recentering
public import CoulombBEC.GridEndpoint

/-!
# One-coordinate random convolution exactly commutes with the step lift
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

open Turn

variable {m : ℕ+} {w : Cell m.val → ℝ}

theorem single_place (i : Fin N) (s : Cell m.val) :
    place i (meshSite s) = meshConfig (Pi.single i s) := by
  funext a
  change _ = meshSite ((Pi.single i s : Sites N m) a.1) a.2
  by_cases h : a.1 = i
  · simp [place,h]
  simp [place,h]

theorem law_cone (hw : ∀ x, 0 ≤ w x) (s : Cell m.val) (f : Sites N m → ℝ)
    (i : Fin N) (X : Torus N) :
    windowAverage (law w) (meshLift f) i (X + place i (meshSite s)) =
      (Turn.cone w s f i (meshLabels m.val X):ℂ) := by
  rw [windowAverage,law_eval hw]
  simp only [meshLift,stepLift,add_assoc,← map_add,Pi.single_add,single_place,meshLabels_add,
    Turn.cone,expect_eq_sum_div_card,card_univ,atom,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_mul,div_mul_eq_mul_div,sum_div]

theorem law_change (hw : ∀ x, 0 ≤ w x) (s : Cell m.val) (f : Sites N m → ℝ) (i : Fin N) :
    windowChange (law w) (meshLift f) (meshSite s) i =
      meshLift (fun Y ↦ Turn.cone w s f i Y - Turn.cone w 0 f i Y) := by
  funext X
  have h := law_cone hw 0 f i X
  rw [map_zero,show place i 0 = 0 by ext a; simp [place],add_zero] at h
  rw [windowChange,law_cone hw,h,← Complex.ofReal_sub]
  rfl

end Fluct

end CoulombBEC
