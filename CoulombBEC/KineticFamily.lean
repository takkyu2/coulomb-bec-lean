module

public import CoulombBEC.KineticLoad

/-!
# Kinetic bound after summing all the isolated pairs
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {δ R P : ℝ}
variable {σ L : ℝ} {X : Torus b.N} {s : Finset (Fin b.N × Fin b.N)}
    {W : (Fin b.N × Fin b.N) → VectorWave b.N}

def pairScale (b : Box) (X : Torus b.N) (e : Fin b.N × Fin b.N)
    (hr : 0 < sep b.side e.1 e.2 X) : ScalePoint b.N :=
  ⟨b.side,b.side_pos,X,sep b.side e.1 e.2 X,hr⟩

def ControlsPairs (b : Box) (X : Torus b.N) (s : Finset (Fin b.N × Fin b.N))
    (W : (Fin b.N × Fin b.N) → VectorWave b.N) (L : ℝ) :=
  ∀ e ∈ s, ∀ hr : 0 < sep b.side e.1 e.2 X,
    VectorWeights (pairScale b X e hr) (W e) (fun a ↦ L * influence b.side X e a.1)

namespace WaveFrame

variable (A : WaveFrame b.side ψ)

theorem kinetic_pairs (hz : A.val X ≠ 0) (hs : FamilyAt b.side σ δ X s) (hd : δ ≤ R)
    (hw : ControlsPairs b X s W L) (hl : 0 < L) (hv : ∀ e a, BoxSmooth b.side (W e a)) :
    (∑ a, ‖∑ e ∈ s, A.kineticField (vectorJet b.side_pos (W e) (hv e)) a X‖^2) ≤
      (3*L*1536) * (48*L*A.kineticEnvelope R X) := by
  have he (e) (ht : e ∈ s) : RowEstimate
      (fun a ↦ A.kineticField (vectorJet b.side_pos (W e) (hv e)) a X)
      (fun a ↦ 3*(L*influence b.side X e a.1)) (48*L*A.pairLoad X e) := by
    have hx := (hw e ht (hs e ht).1.pos).kinetic A
    convert hx using 1 <;> try rfl
    unfold pairLoad
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun c _ ↦ by simp only [pairScale]; ring
  have hm (a : Axis b.N) : ∑ e ∈ s, 3*(L*influence b.side X e a.1) ≤ 3*L*1536 := by
    rw [← mul_sum,← mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs.column _) (by positivity)
  refine ((RowEstimate.sum he).square (by positivity) hm).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.pairLoad_sum hz hs hd)
    (by positivity)) (by positivity)

end WaveFrame

end CoulombBEC
