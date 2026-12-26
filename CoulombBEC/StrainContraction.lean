module

public import CoulombBEC.StrainPiece
public import CoulombBEC.RowEstimate

/-!
# All kinetic components of a single smooth vector field
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {x : ScalePoint N} {V : VectorWave N} {u : Axis N → ℝ}
variable {f : Amp N} {ℓ : ℝ}

namespace WaveFrame
variable (A : WaveFrame ℓ f)

def strainLoad (X : Torus N) (c : Axis N) :=
  (∑ k, A.relativeEntry X c k ^ 2) + 2 * A.diagonalEntry X c ^ 2

theorem load_nn (X : Torus N) (c : Axis N) : 0 ≤ A.strainLoad X c :=
  add_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

theorem contract_strain {T : Axis N → Axis N → Axis N → ℝ} (h : TensorMargins T u)
    (r : ℝ) (X : Torus N) :
    ∑ a, ∑ c, ∑ k, T a c k * (16*A.strainSquare r X c k) ≤
      16 * ∑ c, u c * (A.strainLoad X c + ‖A.D c X‖^2 / r^2) := by
  let G (c : Axis N) := (∑ k, A.relativeEntry X c k^2) + A.diagonalEntry X c^2 +
    ‖A.D c X‖^2 / r^2
  let H (k : Axis N) := A.diagonalEntry X k ^ 2
  have hg (c) : 0 ≤ G c := add_nonneg (add_nonneg
    (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)) (by positivity)
  have hh (k) : 0 ≤ H k := sq_nonneg _
  have he (a c k) : T a c k * (16*A.strainSquare r X c k) ≤
      16 * (T a c k * G c + T a c k * H k) := by
    rw [← mul_add,mul_left_comm (16:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (h.nn _ _ _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold strainSquare G H
    linarith only [single_le_sum (f := fun k ↦ A.relativeEntry X c k ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ k)]
  refine (sum_le_sum fun a _ ↦ sum_le_sum fun c _ ↦ sum_le_sum fun k _ ↦ he a c k).trans ?_
  simp only [← mul_sum,sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (add_le_add (h.contract_first hg) (h.contract_second hh)).trans_eq ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  unfold G H strainLoad
  ring

end WaveFrame

theorem VectorWeights.kinetic (h : VectorWeights x V u) (A : WaveFrame x.side f) :
    RowEstimate (fun a ↦ A.kineticField (vectorJet x.hl V h.smooth) a x.pos)
      (fun a ↦ 3*u a) (16 * ∑ c, 3*u c*(A.strainLoad x.pos c + ‖A.D c x.pos‖^2/x.r^2)) := by
  refine ⟨_,?_,A.contract_strain h.strain x.r x.pos⟩
  intro a
  simp only [WaveFrame.kineticField,Finset.sum_apply]
  exact (WeightedEstimate.sum (s := univ) fun c _ ↦ WeightedEstimate.sum (s := univ)
    fun k _ ↦ h.estimate A a c k).mono (h.strain.left a) le_rfl

end CoulombBEC
