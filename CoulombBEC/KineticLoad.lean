module

public import CoulombBEC.StrainContraction

/-!
# Total cost of fixed-label and separation-weighted gradient errors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {δ R P : ℝ}

namespace WaveFrame

variable (A : WaveFrame b.side ψ)

variable {σ L : ℝ} {X : Torus b.N} {s : Finset (Fin b.N × Fin b.N)}
    {W : (Fin b.N × Fin b.N) → VectorWave b.N}

def kineticEnvelope (R : ℝ) (X : Torus b.N) :=
  1536 * (A.tensorPower X + 2*A.quarticPower X) + b.density^2 * A.speedMajorant R X

def pairLoad (X : Torus b.N) (e : Fin b.N × Fin b.N) :=
  ∑ c : Axis b.N, influence b.side X e c.1 *
    (A.strainLoad X c + ‖A.D c X‖^2 / sep b.side e.1 e.2 X ^ 2)

theorem pairLoad_sum (hz : A.val X ≠ 0) (hs : FamilyAt b.side σ δ X s) (hd : δ ≤ R) :
    ∑ e ∈ s, A.pairLoad X e ≤ A.kineticEnvelope R X := by
  have he : ∑ c, A.strainLoad X c = A.tensorPower X + 2*A.quarticPower X := by
    simp only [strainLoad,sum_add_distrib,← mul_sum,tensorPower,quarticPower,relativeEntry,
      diagonalEntry]
  simp only [pairLoad,mul_add,sum_add_distrib,kineticEnvelope,← he]
  refine add_le_add ?_ ?_
  · rw [sum_comm,mul_sum]
    refine sum_le_sum fun c _ ↦ ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hs.column _) (A.load_nn X c)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.speed_control hz hs hd) (sq_nonneg _))
  rw [sum_comm,mul_sum]
  refine le_of_eq (sum_congr rfl fun c _ ↦ ?_)
  have hp := b.density_pos
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : b.density^2 ≠ 0),sum_mul]
  exact sum_congr rfl fun e _ ↦ by ring

def kineticExpense (d R P : ℝ) :=
  1536 * (5 * hessianConstant / P^4) + d^2 *
    (2 * (velocityCost R / P^2) + (3 * tailExpense d R + 2 * (hessianConstant / P^4)) / d)

theorem kineticEnvelope_budget (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hr : 0 < R) (hs : R < b.side/4) :
    IntBudget volume (A.kineticEnvelope R) (b.N * kineticExpense b.density R P) := by
  have h₁ := ((A.tensor_budget h hl hp hd).add
    ((A.quartic_budget h hl hp hd).scale zero_le_two)).scale (by norm_num : (0:ℝ) ≤ 1536)
  have h₂ := (A.speed_majorant_budget h hl hp hd hr hs).scale (sq_nonneg b.density)
  exact (h₁.add h₂).weaken (le_of_eq (by unfold kineticExpense; ring))

end WaveFrame

end CoulombBEC
