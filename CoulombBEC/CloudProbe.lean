module

public import CoulombBEC.ProbeDifference
public import CoulombBEC.SpatialSteps

/-!
# The sampled dipole and its mutual interaction matrix
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ}

def cloudSignal (ℓ : ℝ) (a : J → Site) (e : Q → J → ℝ) (w : Bool)
    (q : Q) (x : Site) := ∑ y, rowCloud ℓ w (x-a y) * e q y

def cloudReading (b : Box) (a : J → Site) (e : Q → J → ℝ) (X : Torus b.N)
    (i : Fin b.N) (q : Q) (v : Decision J) :=
  cloudSignal b.side a e v.isSome q (landed a (site X i) v)

def cloudDeviation (b : Box) (a : J → Site) (e : Q → J → ℝ) (X : Torus b.N)
    (i : Fin b.N) (q : Q) := ∑ y, probeToll b (site X i-a y) * |e q y|

def mutualProbes (ℓ : ℝ) (a : J → Site) (e : Q → J → ℝ) (q r : Q) :=
  |∑ y, cloudSignal ℓ a e true q (a y) * e r y|

def cloudMeter (b : Box) (a : J → Site) (e : Q → J → ℝ) (q : Q) (X : Torus b.N) :=
  (∑ i, cloudSignal b.side a e false q (site X i)) / b.density

omit [Fintype Q] in
theorem cloudSignal_le (hl : 1 < b.side/2) (he : ∀ q, ∑ y, |e q y| ≤ 2)
    (w : Bool) (q : Q) (x : Site) :
    |cloudSignal b.side a e w q x| ≤ pointAverageCost 1 * 2 := by
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (he q) pointCost_pos.le))
  rw [mul_sum]
  exact sum_le_sum fun y _ ↦ (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right
    (rowCloud_bound hl w _) (abs_nonneg _))

omit [Fintype Q] in
theorem SpatialRule.cloud_readout (m : SpatialRule b s a μ) (e : Q → J → ℝ)
    (X : Torus b.N) (i : Fin b.N) (q : Q) :
    |draw (unitOrbit b a μ X i) (cloudReading b a e X i q) - cloudReading b a e X i q none|
      ≤ cloudDeviation b a e X i q := by
  simp only [draw,cloudReading,cloudSignal,sum_mul]
  rw [sum_comm,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ ↦ ?_)
  have he := m.unit_error X i (a y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  rw [← abs_mul,sub_mul,draw,sum_mul]
  exact le_of_eq (congrArg abs (congrArg (· - oneCloud b.side (site X i-a y)*e q y)
    (sum_congr rfl fun z _ ↦ mul_right_comm _ _ _)))

theorem meter_benefit (a : J → Site) (e : Q → J → ℝ) (X : Torus b.N)
    (A : Fin b.N → Q → ℝ) :
    probeBenefit A (atSource (cloudReading b a e X)) =
      b.density * ∑ q, totalPulse A q * cloudMeter b a e q X := by
  rw [probeBenefit,mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [mul_left_comm,cloudMeter,mul_div_cancel₀ _ b.density_pos.ne']
  rfl

end CoulombBEC
