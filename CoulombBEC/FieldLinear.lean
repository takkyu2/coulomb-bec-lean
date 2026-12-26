module

public import CoulombBEC.RelativeDual
public import CoulombBEC.WeightedRatio

/-!
# Linearity of a dual flux and its norm domain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {f g : Amp b.N}

abbrev VectorWave (N : ℕ) := Axis N → FieldFn N

def FiniteField (V : VectorWave N) := ∀ a, MemLp (V a) 2 volume

def fieldMass (V : VectorWave N) := ∑ a, normSq (V a)

variable {V W : VectorWave N}

theorem FiniteField.add (h : FiniteField V) (k : FiniteField W) : FiniteField (V+W) :=
  fun a ↦ (h a).add (k a)

theorem FiniteField.sub (h : FiniteField V) (k : FiniteField W) : FiniteField (V-W) :=
  fun a ↦ (h a).sub (k a)

theorem FiniteField.smul (h : FiniteField V) (c : ℂ) : FiniteField (c • V) :=
  fun a ↦ (h a).const_mul _

theorem FiniteField.mass_nn (V : VectorWave N) : 0 ≤ fieldMass V :=
  sum_nonneg fun _ _ ↦ normSq_nn _

theorem vec_lp {U : VectorWave N} {F : FieldFn N}
    (hu : ∀ a, BoundedWave (U a)) (hf : MemLp F 2 volume) : FiniteField (fun a ↦ U a * F) :=
  fun a ↦ (hu a).lp hf

namespace WaveFrame

variable (A : WaveFrame b.side f) (B : WaveFrame b.side g) {C D : VectorWave b.N}

theorem functional_add (h : Ground b f) (hz : Domain b.side g) (hc : FiniteField C)
    (hd : FiniteField D) : A.fluxFunctional B (C+D) =
      A.fluxFunctional B C + A.fluxFunctional B D := by
  rw [fluxFunctional,fluxFunctional,fluxFunctional,← sum_add_distrib]
  exact sum_congr rfl fun a _ ↦ wavePair_right_add (hc a) (hd a) ((A.rel_form B h hz).1 a)

theorem functional_sub (h : Ground b f) (hz : Domain b.side g) (hc : FiniteField C)
    (hd : FiniteField D) : A.fluxFunctional B (C-D) =
      A.fluxFunctional B C - A.fluxFunctional B D := by
  rw [fluxFunctional,fluxFunctional,fluxFunctional,← sum_sub_distrib]
  exact sum_congr rfl fun a _ ↦ wavePair_sub ((A.rel_form B h hz).1 a) (hc a) (hd a)

theorem functional_smul (C : VectorWave b.N) (r : ℂ) :
    A.fluxFunctional B (r • C) = r * A.fluxFunctional B C := by
  rw [fluxFunctional,fluxFunctional,mul_sum]
  exact sum_congr rfl fun a _ ↦ wavePair_smul _ _ _

theorem functional_coeff (h : Ground b f) (hc : ∀ a, BoundedWave (C a)) :
    A.fluxFunctional B (fun a ↦ C a * A.val) = ∑ a, A.flux B a (C a) :=
  sum_congr rfl fun a _ ↦ (A.flux_pair B h a (hc a)).symm

end WaveFrame

end CoulombBEC
