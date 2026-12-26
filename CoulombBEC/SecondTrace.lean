module

public import CoulombBEC.MixedIdentity

/-!
# Second-order kinetic commutator on the H² graph with no third derivatives of the waves
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}
  {a c k : Axis N} {U V G Z T : FieldFn N}

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

theorem mixed_symm (a k : Axis N) (U X : FieldFn N) :
    testPair U X (A.H k a) = testPair U X (A.H a k) := by
  rw [testPair_apply,testPair_apply]
  apply integral_congr_ae
  filter_upwards [A.symm k a] with x hx
  rw [hx]

theorem mixed_left (a k : Axis N) (U X : FieldFn N) :
    testPair U (A.H k a) X = testPair U (A.H a k) X := by
  rw [testPair_apply,testPair_apply]
  apply integral_congr_ae
  filter_upwards [A.symm k a] with x hx
  rw [hx]

def tensorTerm (a c k : Axis N) (Z T : FieldFn N) :=
  2 * testPair Z (B.D a) (A.H c k) + testPair T (B.D a) (A.D c)

theorem trace_block (ha : AxisJet ℓ a U V) (hc : AxisJet ℓ c U G)
    (hk : AxisJet ℓ k U Z) (ht : AxisJet ℓ k Z T) :
    A.secondForm B a c U V G (B.H k k) (A.H k k) = A.tensorTerm B a c k Z T := by
  have h₁ := ha.curl hk (B.diff2 k a) (B.diff2 k k) (A.diff2 c a) (A.diff2 c k)
  have h₂ := hc.curl_left hk (B.diff2 a c) (B.diff2 a k) (A.diff2 k c) (A.diff2 k k)
  rw [B.mixed_left a k,B.mixed_left a k] at h₁
  rw [A.mixed_symm c k,A.mixed_symm c k] at h₂
  rw [secondForm,tensorTerm]
  linear_combination h₁ - h₂ + ht.by_parts (B.diff2 a k) (A.diff2 c k)

theorem trace_second {D H : Axis N → FieldFn N}
    (hd : ∀ j, AxisJet ℓ j U (D j)) (hh : ∀ j, AxisJet ℓ j (D j) (H j)) (a c : Axis N) :
    A.secondForm B a c U (D a) (D c) B.trace A.trace =
      ∑ k, A.tensorTerm B a c k (D k) (H k) := by
  have hu := (hd a).val
  unfold trace
  rw [secondForm,
    testPair_sum_left hu (A.second c a).lp (fun k _ ↦ (B.second k k).lp),
    testPair_sum_left (hd a).coeff (A.first c).lp (fun k _ ↦ (B.second k k).lp),
    testPair_sum_right hu (B.second a c).lp (fun k _ ↦ (A.second k k).lp),
    testPair_sum_right (hd c).coeff (B.first a).lp (fun k _ ↦ (A.second k k).lp),
    ← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ A.trace_block B (hd a) (hd c) (hd k) (hh k)

end WaveFrame

end CoulombBEC
