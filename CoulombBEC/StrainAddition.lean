module

public import CoulombBEC.StrainPotential

/-!
# Linearity of potential contributions on the full graph domain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {X Y U Z : FieldFn N}

theorem testPair_left_add (hu : BoundedWave U) (hx : MemLp X 2 volume)
    (hy : MemLp Y 2 volume) (hz : MemLp Z 2 volume) :
    testPair U (X+Y) Z = testPair U X Z + testPair U Y Z :=
  wavePair_left_add hx hy (hu.lp hz)

theorem testPair_right_add (hu : BoundedWave U) (hz : MemLp Z 2 volume)
    (hx : MemLp X 2 volume) (hy : MemLp Y 2 volume) :
    testPair U Z (X+Y) = testPair U Z X + testPair U Z Y := by
  rw [testPair,mul_add]
  exact wavePair_right_add (hu.lp hx) (hu.lp hy) hz

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g) (v : StrainJet ℓ N)
  {L R M S : FieldFn N}

theorem first_add (hl : MemLp L 2 volume) (hr : MemLp R 2 volume)
    (hm : MemLp M 2 volume) (hs : MemLp S 2 volume) :
    A.firstChange B v (L+M) (R+S) = A.firstChange B v L R + A.firstChange B v M S := by
  rw [firstChange,firstChange,firstChange,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [firstForm,testPair_left_add (v.first a a).val hl hm (A.first a).lp,
    testPair_right_add (v.first a a).val (B.first a).lp hr hs,
    testPair_left_add (v.first a a).coeff hl hm A.base.lp,
    testPair_right_add (v.first a a).coeff B.base.lp hr hs]
  ring

theorem second_add (hl : MemLp L 2 volume) (hr : MemLp R 2 volume)
    (hm : MemLp M 2 volume) (hs : MemLp S 2 volume) :
    A.secondChange B v (L+M) (R+S) = A.secondChange B v L R + A.secondChange B v M S := by
  have hx (a c : Axis N) {U V G : FieldFn N}
      (hu : BoundedWave U) (hv : BoundedWave V) (hg : BoundedWave G) :
      A.secondForm B a c U V G (L+M) (R+S) =
        A.secondForm B a c U V G L R + A.secondForm B a c U V G M S := by
    simp only [secondForm,testPair_left_add hu hl hm (A.second c a).lp,
      testPair_right_add hu (B.second a c).lp hr hs,testPair_left_add hv hl hm (A.first c).lp,
      testPair_right_add hg (B.first a).lp hr hs]
    ring
  rw [secondChange,secondChange,secondChange,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [hx c a (v.first a c).coeff (v.second a c c).coeff (v.second a c a).coeff,
    hx a c (v.first a c).coeff (v.second a c a).coeff (v.second a c c).coeff]
  ring

end WaveFrame

end CoulombBEC
