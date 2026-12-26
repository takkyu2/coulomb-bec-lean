module

public import CoulombBEC.StrainSum

/-!
# The full kinetic interaction of localized pair displacements
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped Classical

def pairSet (N : ℕ) : Finset (Fin N × Fin N) := univ.filter fun e ↦ e.1 ≠ e.2

def nearSet {N : ℕ} (ℓ σ δ : ℝ) (X : Torus N) :=
  (pairSet N).filter fun e ↦ Isolated ℓ σ e.1 e.2 X ∧ sep ℓ e.1 e.2 X ≤ δ

theorem nearSet_family {N : ℕ} (ℓ σ δ : ℝ) (X : Torus N) :
    FamilyAt ℓ σ δ X (nearSet ℓ σ δ X) :=
  fun _ he ↦ (mem_filter.mp he).2

variable {b : Box} {ψ : Amp b.N} {δ R P : ℝ}
variable {σ L : ℝ} {X : Torus b.N} {s : Finset (Fin b.N × Fin b.N)}
    {W : (Fin b.N × Fin b.N) → VectorWave b.N}

structure LocalPairs (b : Box) (σ δ L : ℝ) (W : (Fin b.N × Fin b.N) → VectorWave b.N) :
    Prop where
  smooth : ∀ e a, BoxSmooth b.side (W e a)
  estimates : ∀ X, ControlsPairs b X (nearSet b.side σ δ X) W L
  off : ∀ X, ∀ e ∈ pairSet b.N, e ∉ nearSet b.side σ δ X → ∀ a, W e a =ᶠ[𝓝 X] 0

def combinePairs (b : Box) (W : (Fin b.N × Fin b.N) → VectorWave b.N)
    (hw : ∀ e a, BoxSmooth b.side (W e a)) :=
  StrainJet.combine (pairSet b.N) (fun e ↦ vectorJet b.side_pos (W e) (hw e))

namespace WaveFrame
variable (A : WaveFrame b.side ψ)

theorem kinetic_control (hz : A.val X ≠ 0) (hw : LocalPairs b σ δ L W)
    (hd : δ ≤ R) (hl : 0 < L) :
    ∑ a, ‖A.kineticField (combinePairs b W hw.smooth) a X‖^2 ≤
      (3*L*1536) * (48*L*A.kineticEnvelope R X) := by
  refine le_trans (le_of_eq ?_) (A.kinetic_pairs hz (nearSet_family _ _ _ _) hd (hw.estimates X)
    hl hw.smooth)
  refine sum_congr rfl fun a _ ↦ ?_
  rw [combinePairs,A.strain_sum]
  congr 2
  exact (sum_subset (filter_subset _ _) (fun e he he' ↦
    A.strain_zero (v := vectorJet b.side_pos (W e) (hw.smooth e)) (hw.off X e he he') a)).symm

theorem kinetic_budget (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hr : 0 < R) (hs : R < b.side/4)
    (hw : LocalPairs b σ δ L W) (hδ : δ ≤ R) (hL : 0 < L) :
    IntBudget volume (fun X ↦ ∑ a, ‖A.kineticField (combinePairs b W hw.smooth) a X‖^2)
      ((3*L*1536) * (48*L*(b.N * kineticExpense b.density R P))) := by
  have he := ((A.kineticEnvelope_budget h hl hp hd hr hs).scale
    (by positivity : 0 ≤ 48*L)).scale (by positivity : 0 ≤ 3*L*1536)
  refine he.mono_ae (integrable_finsetSum _
    (fun a _ ↦ normSq_int (A.kinetic_finite (combinePairs b W hw.smooth) h a))).aestronglyMeasurable ?_
  filter_upwards [h.nonvanishing A.base] with X hz
  exact ⟨sum_nonneg fun _ _ ↦ sq_nonneg _,A.kinetic_control hz hw hδ hL⟩

end WaveFrame

end CoulombBEC
