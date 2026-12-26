module

public import CoulombBEC.PhysicalLine

/-!
# Integration by parts for compact real tests and physical plane waves
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

structure CompactTest (u : Space → ℝ) : Prop where
  cont : Continuous u
  compact : HasCompactSupport u

variable {u v U V : Space → ℝ} {f : ℝ → ℝ}

theorem CompactTest.product (hu : CompactTest u) (hv : Continuous v) :
    CompactTest (fun x ↦ u x * v x) := ⟨hu.cont.mul hv,hu.compact.mul_right (f' := v)⟩

theorem CompactTest.plus (hu : CompactTest u) (hv : CompactTest v) :
    CompactTest (fun x ↦ u x + v x) := ⟨hu.cont.add hv.cont,hu.compact.add hv.compact⟩

theorem CompactTest.integrable (hu : CompactTest u) : Integrable u volume :=
  hu.cont.integrable_of_hasCompactSupport hu.compact

theorem CompactTest.pair (hu : CompactTest u) (hv : Continuous v) :
    Integrable (fun x ↦ v x * u x) volume :=
  (hv.mul hu.cont).integrable_of_hasCompactSupport (hu.compact.mul_left (f := v))

theorem AwayJet.test (hf : AwayJet f) : CompactTest (fun x ↦ f ‖x‖) :=
  ⟨hf.lift_cont,hf.lift_compact⟩

theorem AwayJet.first_test (hf : AwayJet f) (i : Three) :
    CompactTest (fun x ↦ radFlux f ‖x‖ * x i) :=
  hf.flux.test.product (by fun_prop)

theorem AwayJet.second_test (hf : AwayJet f) (i : Three) :
    CompactTest (radSecond f i) :=
  hf.flux.test.plus (hf.flux.next.over.test.product
    (v := fun x ↦ (x i)^2) (by fun_prop))

theorem CompactTest.ibp (hu : CompactTest u) (hU : CompactTest U)
    (hv : Continuous v) (hV : Continuous V) {a : Space}
    (hdu : ∀ x, HasLineDerivAt ℝ u (U x) x a)
    (hdv : ∀ x, HasLineDerivAt ℝ v (V x) x a) :
    ∫ x, v x * U x = -∫ x, V x * u x :=
  integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := v) (f' := V) (g := u) (g' := U)
    (v := a) (hu.pair hV) (hU.pair hv) (hu.pair hv)
    (fun x _ ↦ hdv x) (fun x _ ↦ hdu x)

theorem inner_line (k : Space) (i : Three) (x : Space) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (x + s • axisUnit i) k) (k i) 0 := by
  simp only [inner_add_left,real_inner_smul_left,axisUnit,
    EuclideanSpace.inner_single_left,map_one,one_mul]
  simpa only [one_mul] using
    ((hasDerivAt_id' (0:ℝ)).mul_const (k i)).const_add (inner ℝ x k)

theorem cosine_line (k : Space) (i : Three) (x : Space) :
    HasLineDerivAt ℝ (fun y ↦ cos (inner ℝ y k))
      (-sin (inner ℝ x k) * k i) x (axisUnit i) := by
  simpa only [HasLineDerivAt,zero_smul,add_zero] using (inner_line k i x).cos

theorem sine_line (k : Space) (i : Three) (x : Space) :
    HasLineDerivAt ℝ (fun y ↦ sin (inner ℝ y k))
      (cos (inner ℝ x k) * k i) x (axisUnit i) := by
  simpa only [HasLineDerivAt,zero_smul,add_zero] using (inner_line k i x).sin

end CoulombBEC
