module

public import CoulombBEC.ResidualIncidence
public import CoulombBEC.PrelimitBound

/-!
# A volume independent cap after removal of the collision cutoff
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N}

theorem vectorPower_three {N : ℕ} (U : VectorWave N) (X : Torus N)
    (f : Fin N → ℝ) (hs : ∀ a, ‖U a X‖^2 ≤ f a.1) :
    vectorPower U X ≤ 3 * ∑ i, f i := by
  refine (sum_le_sum (s:=univ) (fun a _ ↦ hs a)).trans_eq ?_
  simp [Axis,Fintype.sum_prod_type,nsmul_eq_mul,mul_sum]

theorem SmallBand.residual_bounds (h : SmallBand b.side R ε p) (hp : p ≠ 0)
    (hx : Clearance b.side 0 X) :
    let t := 6 * shortScale (energy b.side p)^2 * shortPower b R X
    let u := 6 * b.N * (outerCost * stressScale b p)^2
    (Clearance b.side ε X → vectorPower (shortResidual b R p ε) X ≤ t) ∧
    vectorPower (shortResidual b R p ε) X ≤ u * collisionWeight b.side X ^ 2 + t := by
  constructor
  · intro hz
    refine (vectorPower_three _ _ (fun i ↦ (shortScale (energy b.side p)*shortRow b R i X)^2)
      (fun a ↦ pow_le_pow_left₀ (norm_nonneg _) (h.short_bound hp hz a) 2)).trans ?_
    simp only [mul_pow,← mul_sum,shortPower]
    have hn : 0 ≤ ∑ i, shortRow b R i X^2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [mul_nonneg (sq_nonneg (shortScale (energy b.side p))) hn]
  refine (vectorPower_three _ _ (fun i ↦
    2*((outerCost * stressScale b p * collisionWeight b.side X)^2 +
      (shortScale (energy b.side p)*shortRow b R i X)^2)) ?_).trans_eq ?_
  · intro a
    refine (pow_le_pow_left₀ (norm_nonneg _) (h.short_dom hp hx a) 2).trans ?_
    nlinarith only [sq_nonneg (outerCost * stressScale b p * collisionWeight b.side X -
      shortScale (energy b.side p)*shortRow b R a.1 X)]
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_pow,shortPower]
  ring

def shortBudget (d R t : ℝ) := 6 * shortScale t ^ 2 * shortExpense d R

namespace WaveFrame

variable (A : WaveFrame b.side ψ)

theorem residual_cap (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hs : ShortMode b.side R p) (hp : p ≠ 0) :
    FieldCap b R p A.val (fun ε a ↦ shortResidual b R p ε a * A.val)
      (b.N * shortBudget b.density R (energy b.side p)) := by
  have hb := A.weighted_budget (h.short_power hl hd A.base hs.pos hs.strict)
  refine ⟨_,6 * b.N * (outerCost * stressScale b p)^2,
    (hb.scale (by positivity : 0 ≤ 6 * shortScale (energy b.side p)^2)).weaken
      (le_of_eq (by unfold shortBudget; ring)),by positivity,?_⟩
  filter_upwards [clearance_ae b.side_pos] with X hx
  intro ε hε
  have hu := hε.residual_bounds hp hx
  rw [vectorPower_mul]
  constructor
  · exact fun hX ↦ (mul_le_mul_of_nonneg_right (hu.1 hX) (sq_nonneg _)).trans_eq
      (by unfold weightedBy; ring)
  exact (mul_le_mul_of_nonneg_right hu.2 (sq_nonneg _)).trans_eq (by unfold weightedBy; ring)

end WaveFrame

end CoulombBEC
