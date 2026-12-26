module

public import CoulombBEC.NearCurvature
public import CoulombBEC.PhysicalSplit

/-!
# The entire short range force contribution is controlled uniformly in the inner radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}
variable {ψ : Amp b.N}

theorem vectorPower_add {N : ℕ} (U V : VectorWave N) (X : Torus N) :
    vectorPower (U+V) X ≤ 2*(vectorPower U X + vectorPower V X) := by
  rw [vectorPower,vectorPower,vectorPower,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [Pi.add_apply,Pi.add_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖U a X‖ - ‖V a X‖)])

theorem vectorPower_rows {N : ℕ} {U : VectorWave N} {X : Torus N} {A : ℝ} {u : Fin N → ℝ}
    (h : ∀ a, ‖U a X‖ ≤ A * u a.1) :
    vectorPower U X ≤ 3*(A^2 * ∑ i, u i^2) := by
  rw [mul_sum]
  exact vectorPower_three U X _ fun a ↦ (pow_le_pow_left₀ (norm_nonneg _) (h a) 2).trans_eq
    (mul_pow _ _ _)

def nearCost (d t : ℝ) :=
  2 * (3 * ((3 * 194 * incidentScale d t)^2 * 4608^2) + 3 * (3 * 3072 * incidentScale d t)^2)

theorem nearCost_nn (d t : ℝ) : 0 ≤ nearCost d t := by unfold nearCost; positivity

theorem SmallBand.near_force (h : SmallBand b.side R ε p) (hp : p ≠ 0)
    (hx : Clearance b.side 0 X) :
    vectorPower ((closeJet b R ε p h).mechanical (shortForce b R ε)) X ≤
      nearCost b.density (energy b.side p) * incidence b (ballKernel b.side R 1) X := by
  let v := closeJet b R ε p h
  let F := shortForce b R ε
  have h₁ := vectorPower_rows (U:=v.linking F) (X:=X)
    (u:=fun i ↦ ∑ k, mixing b R ε X i k * incidentSpeed b R X k) (h.near_link hp hx)
  have h₂ := vectorPower_rows (U:=v.curvature F) (X:=X)
    (u:=incidentSpeed b R X) (h.near_curvature hp hx)
  have hk := (nearSet_family b.side (ε/2) R X).mix_square b.side_pos
    (incidentSpeed b R X) (incidentSpeed_nn _ _ _)
  refine (vectorPower_add (v.linking F) (v.curvature F) X).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hk (sq_nonneg _)) (by norm_num))) h₂) zero_le_two).trans_eq ?_)
  unfold nearCost incidence incidentSpeed
  ring

def nearExpense (d R t : ℝ) := nearCost d t * ballExpense d R

theorem WaveFrame.near_cap (A : WaveFrame b.side ψ) (h : Ground b ψ)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (hs : ShortMode b.side R p) :
    FieldCap b R p A.val (A.nearMechanical R p)
      (b.N * nearExpense b.density R (energy b.side p)) := by
  have hb : IntBudget (positionLaw A.val) (incidence b (ballKernel b.side R 1))
      (b.N * ballExpense b.density R) :=
    h.coulomb_ball hl hd A.base hs.pos (by linarith [hs.strict])
  refine FieldCap.uniform ((A.weighted_budget (hb.scale (nearCost_nn b.density (energy b.side p)))).weaken
    (le_of_eq (by unfold nearExpense; ring))) ?_
  filter_upwards [clearance_ae b.side_pos] with X hx
  intro ε hε
  change vectorPower (fun a ↦ (flowJet b R p ε).mechanical (shortForce b R ε) a * A.val) X ≤ _
  rw [flowJet_eq hε,vectorPower_mul]
  exact mul_le_mul_of_nonneg_right (hε.near_force hp hx) (sq_nonneg _)

end CoulombBEC
