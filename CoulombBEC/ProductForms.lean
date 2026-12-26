module

public import CoulombBEC.FluxForm

/-!
# Weak first- and second-order commutators with a multiplication operator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a : Axis N} {U V W T X Y P Q : FieldFn N}

theorem testPair_left {W : FieldFn N} (hw : ∀ x, conj (W x) = W x) (U X Y : FieldFn N) :
    testPair U (W*X) Y = testPair (U*W) X Y := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,map_mul,hw]
  ring

theorem testPair_right (U X Y W : FieldFn N) :
    testPair U X (W*Y) = testPair (U*W) X Y := by
  rw [testPair,testPair,mul_assoc]

theorem AxisJet.product_ibp (hu : AxisJet ℓ a U V) (hw : AxisJet ℓ a W T)
    (hx : Derivative (axisLine ℓ a) X P) (hy : Derivative (axisLine ℓ a) Y Q) :
    testPair (U*W) P Y = testPair (U*W) X Q + testPair (V*W) X Y + testPair (U*T) X Y := by
  rw [(hu.mul hw).by_parts hx hy,testPair_add (hu.coeff.mul hw.val)
    (hu.val.mul hw.coeff) hx.1 hy.1,add_assoc]

namespace WaveFrame

variable {f g : Amp N} (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

def firstForm (a : Axis N) (U V L R : FieldFn N) :=
  2 * (testPair U L (A.D a) - testPair U (B.D a) R) +
    testPair V L A.val + testPair V B.val R

def secondForm (a c : Axis N) (U V G L R : FieldFn N) :=
  testPair U L (A.H c a) + testPair V L (A.D c) -
    testPair U (B.H a c) R + testPair G (B.D a) R

theorem potential_first (hu : AxisJet ℓ a U V) (hw : AxisJet ℓ a W T)
    (hr : ∀ x, conj (W x) = W x) :
    A.firstForm B a U V (W*B.val) (W*A.val) = -2 * testPair (U*T) B.val A.val := by
  simp only [firstForm,testPair_left hr,testPair_right]
  linear_combination -2 * hu.product_ibp hw (B.diff a) (A.diff a)

theorem potential_second {c : Axis N} {G S : FieldFn N}
    (hu : AxisJet ℓ a U V) (hg : AxisJet ℓ c U G)
    (hw : AxisJet ℓ a W T) (hs : AxisJet ℓ c W S)
    (hr : ∀ x, conj (W x) = W x) :
    A.secondForm B a c U V G (W*B.val) (W*A.val) =
      -(testPair (U*T) B.val (A.D c) + testPair (U*S) (B.D a) A.val) := by
  simp only [secondForm,testPair_left hr,testPair_right]
  linear_combination -(hu.product_ibp hw (B.diff a) (A.diff2 c a)) -
    hg.product_ibp hs (B.diff2 a c) (A.diff c)

end WaveFrame

end CoulombBEC
