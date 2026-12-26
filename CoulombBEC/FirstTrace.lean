module

public import CoulombBEC.SecondTrace

/-!
# Weak virial commutator with a nonconstant vector field
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}
  {a k : Axis N} {U V Z T P : FieldFn N}

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

def strainTerm (a k : Axis N) (Z P : FieldFn N) :=
  2 * (testPair Z (B.D k) (A.D a) + testPair Z (B.D a) (A.D k)) +
    testPair P B.val A.val

theorem strain_block (ha : AxisJet ℓ a U V) (hk : AxisJet ℓ k U Z)
    (ht : AxisJet ℓ k V T) (hp : AxisJet ℓ k T P) :
    A.firstForm B a U V (B.H k k) (A.H k k) = A.strainTerm B a k Z P := by
  have h₁ := hk.by_parts (B.diff2 k k) (A.diff2 a k)
  have h₂ := hk.by_parts (B.diff2 a k) (A.diff2 k k)
  have h₃ := ha.by_parts (B.diff2 k a) (A.diff2 k a)
  rw [B.mixed_left a k,A.mixed_symm a k] at h₃
  rw [firstForm,strainTerm]
  linear_combination 2 * h₁ + 2 * h₂ - 2 * h₃ +
    ht.by_parts (B.diff2 k k) (A.diff k) - ht.by_parts (B.diff k) (A.diff2 k k) +
    hp.by_parts (B.diff k) (A.diff k)

theorem trace_first {D H L : Axis N → FieldFn N}
    (hd : ∀ j, AxisJet ℓ j U (D j)) (a : Axis N)
    (hh : ∀ j, AxisJet ℓ j (D a) (H j)) (hl : ∀ j, AxisJet ℓ j (H j) (L j)) :
    A.firstForm B a U (D a) B.trace A.trace =
      ∑ k, A.strainTerm B a k (D k) (L k) := by
  have hu := (hd a).val
  unfold trace
  rw [firstForm,
    testPair_sum_left hu (A.first a).lp (fun k _ ↦ (B.second k k).lp),
    testPair_sum_right hu (B.first a).lp (fun k _ ↦ (A.second k k).lp),
    testPair_sum_left (hd a).coeff A.base.lp (fun k _ ↦ (B.second k k).lp),
    testPair_sum_right (hd a).coeff B.base.lp (fun k _ ↦ (A.second k k).lp),
    ← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ A.strain_block B (hd a) (hd k) (hh k) (hl k)

end WaveFrame

end CoulombBEC
