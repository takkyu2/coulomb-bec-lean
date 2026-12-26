module

public import CoulombBEC.PointGraph
public import CoulombBEC.AxisAlgebra

/-!
# A physical wave with its first and second momenta on the full labelled space
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

structure WaveFrame (ℓ : ℝ) (f : Amp N) where
  val : FieldFn N
  D : Axis N → FieldFn N
  H : Axis N → Axis N → FieldFn N
  base : RealWave val f
  first : ∀ a, RealWave (D a) (momentum ℓ a f)
  second : ∀ a c, RealWave (H a c) (momentum ℓ c (momentum ℓ a f))

theorem Regular.frame (hf : Regular ℓ f) : Nonempty (WaveFrame ℓ f) := by
  obtain ⟨A,hA⟩ := hf.domain.real_wave
  obtain ⟨D,hD⟩ := hf.domain.momentum_fields
  obtain ⟨H,hH⟩ := hf.second_fields
  exact ⟨A,D,H,hA,hD,hH⟩

namespace WaveFrame
variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

theorem diff (a : Axis N) : Derivative (axisLine ℓ a) A.val (A.D a) :=
  A.base.derivative (A.first a)

theorem diff2 (a c : Axis N) : Derivative (axisLine ℓ c) (A.D a) (A.H a c) :=
  (A.first a).derivative (A.second a c)

theorem symm (a c : Axis N) : A.H a c =ᵐ[volume] A.H c a := by
  have ha := A.second a c
  have hc := A.second c a
  apply fc_unique ha.lp hc.lp
  funext k
  rw [ha.formula,hc.formula,momentum,momentum,momentum,momentum]
  rw [mul_left_comm]

def trace : FieldFn N := fun X ↦ ∑ a, A.H a a X

theorem laplace : RealWave A.trace (lap ℓ f) := by
  have he : lap ℓ f = ∑ a, momentum ℓ a (momentum ℓ a f) := by
    funext x
    rw [lap,free_components,sum_mul,Finset.sum_apply]
    simp only [momentum,sq,mul_assoc]
  rw [he]
  exact RealWave.sum univ fun a _ ↦ A.second a a

def rel (a : Axis N) := relativeGrad A.val B.val (A.D a) (B.D a)

def flux (a : Axis N) (U : FieldFn N) :=
  testPair U (B.D a) A.val + testPair U B.val (A.D a)

theorem flux_add (a : Axis N) {U V : FieldFn N} (hu : BoundedWave U) (hv : BoundedWave V) :
    A.flux B a (U+V) = A.flux B a U + A.flux B a V := by
  rw [flux,flux,flux,testPair_add hu hv (B.first _).lp A.base.lp,
    testPair_add hu hv B.base.lp (A.first _).lp]
  ring

theorem flux_smul (a : Axis N) (U : FieldFn N) (c : ℂ) :
    A.flux B a (c • U) = c * A.flux B a U := by
  rw [flux,flux,testPair_smul,testPair_smul,mul_add]

theorem flux_ibp {a : Axis N} {U V : FieldFn N} (h : AxisJet ℓ a U V) :
    A.flux B a V = testPair U (B.H a a) A.val - testPair U B.val (A.H a a) := by
  unfold flux
  linear_combination -(h.by_parts (B.diff2 a a) (A.diff a)) -
    (h.by_parts (B.diff a) (A.diff2 a a))

end WaveFrame

end CoulombBEC
