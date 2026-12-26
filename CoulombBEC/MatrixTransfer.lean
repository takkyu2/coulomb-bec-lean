module

public import CoulombBEC.HaarMesh
public import CoulombBEC.KernelNorm

/-!
# Transferring operator bounds to discrete matrices through isometric lifts
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators
variable {A : Type} [Fintype A] {N : ℕ} {c δ : ℝ}

def rms (f : A → ℝ) := Real.sqrt (𝔼 x, f x ^ 2)

def matAvg (k : A → A → ℝ) (f : A → ℝ) (x : A) := 𝔼 y, k x y * f y

def MatrixCap (k : A → A → ℝ) (c : ℝ) : Prop :=
  ∀ f, rms (matAvg k f) ≤ c * rms f

def KernelCap (K : Torus N → Torus N → ℝ) (c : ℝ) : Prop :=
  RowFinite K ∧ ∀ F : FieldFn N, MemLp F 2 volume →
    MemLp (kernelOp K F) 2 volume ∧ waveSize (kernelOp K F) ≤ c * waveSize F

def stepLift (q : Torus N → A) (f : A → ℝ) : FieldFn N := fun X ↦ (f (q X):ℂ)

def stepRows (q : Torus N → A) (k : A → A → ℝ) (X Y : Torus N) := k (q X) (q Y)

variable [AddCommGroup A] {q : Torus N → A} {ι : A →+ Torus N}
    {K : Torus N → Torus N → ℝ} {k : A → A → ℝ}

theorem HaarMesh.step_size (h : HaarMesh q ι) (f : A → ℝ) :
    waveSize (stepLift q f) = rms f := by
  simp only [waveSize,normSq,stepLift,Complex.norm_real,Real.norm_eq_abs,sq_abs,rms]
  rw [h.mean (fun y ↦ f y ^ 2)]

theorem HaarMesh.lift_matrix (h : HaarMesh q ι) (k : A → A → ℝ) (f : A → ℝ) :
    stepLift q (matAvg k f) = kernelOp (stepRows q k) (stepLift q f) := by
  funext X
  simp only [stepLift,matAvg,kernelOp,stepRows,← Complex.ofReal_mul,integral_complex_ofReal]
  rw [h.mean (fun y ↦ k (q X) y * f y)]

theorem HaarMesh.transfer (h : HaarMesh q ι) (hc : KernelCap K c) (hδ : 0 ≤ δ)
    (ha : ∀ᵐ X, ∀ᵐ Y, |k (q X) (q Y) - K X Y| ≤ δ) : MatrixCap k (δ+c) := by
  intro f
  have hf : MemLp (stepLift q f) 2 volume := h.lp (fun j ↦ (f j:ℂ)) _
  have hg : MemLp (stepLift q (matAvg k f)) 2 volume := h.lp
    (fun j ↦ (matAvg k f j:ℂ)) _
  have hi : RowFinite (stepRows q k) := fun X ↦ h.lp (k (q X)) _
  obtain ⟨hu,hb⟩ := hc.2 _ hf
  rw [← h.step_size,← h.step_size,add_mul]
  apply le_trans (waveSize_add_le hg hu)
  rw [h.lift_matrix]
  exact add_le_add (kernelOp_error hi hc.1 ha hδ hf) hb

end CoulombBEC
