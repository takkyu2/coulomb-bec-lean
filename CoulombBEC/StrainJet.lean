module

public import CoulombBEC.GraphTest
public import CoulombBEC.FirstTrace
public import CoulombBEC.RelativeTensor
public import CoulombBEC.PlaneFlux

/-!
# Components and trace derivatives of a vector field on configuration space
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ}

structure StrainJet (ℓ : ℝ) (N : ℕ) where
  val : Axis N → FieldFn N
  d : Axis N → Axis N → FieldFn N
  dd : Axis N → Axis N → Axis N → FieldFn N
  ddd : Axis N → Axis N → Axis N → FieldFn N
  first : ∀ a c, AxisJet ℓ c (val a) (d a c)
  second : ∀ a c k, AxisJet ℓ k (d a c) (dd a c k)
  third : ∀ a c k, AxisJet ℓ k (dd a c k) (ddd a c k)

namespace StrainJet
variable (v : StrainJet ℓ N)

def scalar : FieldFn N := ∑ a, ∑ k, v.ddd a a k

def drag (F : Axis N → FieldFn N) := ∑ a, v.val a * F a

def twist (F : Axis N → FieldFn N) (a : Axis N) :=
  ∑ c, (v.d a c * F c + v.d c a * F c)

theorem scalar_bdd : BoundedWave v.scalar :=
  BoundedWave.sum fun a _ ↦ BoundedWave.sum fun k _ ↦ (v.third a a k).coeff

theorem drag_bdd {F : Axis N → FieldFn N} (hf : ∀ a, BoundedWave (F a)) :
    BoundedWave (v.drag F) := BoundedWave.sum fun a _ ↦ ((v.first a a).val.mul (hf a))

theorem twist_bdd {F : Axis N → FieldFn N} (hf : ∀ a, BoundedWave (F a)) (a : Axis N) :
    BoundedWave (v.twist F a) := BoundedWave.sum fun c _ ↦
  (((v.first a c).coeff.mul (hf c)).add ((v.first c a).coeff.mul (hf c)))

end StrainJet

namespace WaveFrame

variable {f g : Amp N} (A : WaveFrame ℓ f) (B : WaveFrame ℓ g) (v : StrainJet ℓ N)

def displacementPair := ∑ a, A.flux B a (v.val a)

def stressPair := ∑ a, ∑ c, (testPair (v.d a c) (B.D c) (A.D a) +
  testPair (v.d a c) (B.D a) (A.D c))

def firstChange (L R : FieldFn N) := ∑ a, A.firstForm B a (v.val a) (v.d a a) L R

def secondChange (L R : FieldFn N) := ∑ a, ∑ c,
  (A.secondForm B c a (v.d a c) (v.dd a c c) (v.dd a c a) L R +
   A.secondForm B a c (v.d a c) (v.dd a c a) (v.dd a c c) L R)

theorem virial_trace :
    A.firstChange B v B.trace A.trace =
      2 * A.stressPair B v + testPair v.scalar B.val A.val := by
  rw [firstChange,stressPair,StrainJet.scalar,testPair_sum (fun a _ ↦ BoundedWave.sum
    (fun k _ ↦ (v.third a a k).coeff)) B.base.lp A.base.lp,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [A.trace_first B (v.first a) a (v.second a a) (v.third a a),
    testPair_sum (fun k _ ↦ (v.third a a k).coeff) B.base.lp A.base.lp,mul_sum,← sum_add_distrib]
  rfl

end WaveFrame

end CoulombBEC
