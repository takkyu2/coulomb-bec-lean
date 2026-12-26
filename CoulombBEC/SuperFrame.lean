module

public import CoulombBEC.FluxForm
public import CoulombBEC.SpectralDual

/-!
# Finite superpositions preserve the two weak derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {S : Set (Amp N)}

def superField (s : Finset S) (c : S → ℝ) (V : S → FieldFn N) : FieldFn N :=
  fun X ↦ ∑ i ∈ s, (c i:ℂ)*V i X

theorem superField_real (s : Finset S) (c : S → ℝ) {V : S → FieldFn N} {v : S → Amp N}
    (h : ∀ i, RealWave (V i) (v i)) :
    RealWave (superField s c V) (∑ i ∈ s, c i • v i) :=
  RealWave.sum s fun i _ ↦ (h i).scale _

theorem momentum_super {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (v : ι → Amp N) (a : Axis N) :
    momentum ℓ a (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • momentum ℓ a (v i) := by
  funext x
  simp only [momentum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]

def superFrame (s : Finset S) (c : S → ℝ) (B : ∀ i : S, WaveFrame ℓ i.val) :
    WaveFrame ℓ (∑ i ∈ s, c i • i.val) where
  val := superField s c fun i ↦ (B i).val
  D a := superField s c fun i ↦ (B i).D a
  H a j := superField s c fun i ↦ (B i).H a j
  base := superField_real s c fun i ↦ (B i).base
  first a := by
    rw [momentum_super]
    exact superField_real s c fun i ↦ (B i).first a
  second a j := by
    rw [momentum_super,momentum_super]
    exact superField_real s c fun i ↦ (B i).second a j

theorem superFrame_rel {f : Amp N} (A : WaveFrame ℓ f)
    (s : Finset S) (c : S → ℝ) (B : ∀ i : S, WaveFrame ℓ i.val) (a : Axis N) :
    A.rel (superFrame s c B) a = superField s c fun i ↦ A.rel (B i) a := by
  funext X
  simp only [WaveFrame.rel,relativeGrad,superFrame,superField,mul_sum,mul_sub,
    sum_sub_distrib,mul_left_comm]

theorem superField_pair (s : Finset S) (c : S → ℝ) {V : S → FieldFn N} {U : FieldFn N}
    (hu : MemLp U 2 volume) (hv : ∀ i, MemLp (V i) 2 volume) :
    wavePair (superField s c V) U = ∑ i ∈ s, (c i:ℂ)*wavePair (V i) U := by
  unfold superField
  rw [wavePair_symm,wavePair_sum hu (s := s) (A := fun i X ↦ (c i:ℂ)*V i X)
    (fun i _ ↦ (hv i).const_mul (c i:ℂ))]
  simp only [map_sum,wavePair_smul,map_mul,Complex.conj_ofReal,← wavePair_symm]

end CoulombBEC
