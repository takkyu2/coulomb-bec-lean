module

public import CoulombBEC.PlaneViews

/-!
# Matrix elements of the two elementary plane-wave operators
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {L R : FieldFn N}

theorem wavePair_real_left (L R : FieldFn N) (r : ℝ) :
    wavePair (fun X ↦ (r:ℂ) * L X) R = (r:ℂ) * wavePair L R := by
  rw [wavePair_symm,wavePair_smul,map_mul,Complex.conj_ofReal,← wavePair_symm]

theorem wavePair_sum_left {ι : Type*} {s : Finset ι} {F : ι → FieldFn N}
    (hr : MemLp R 2 volume) (hf : ∀ i ∈ s, MemLp (F i) 2 volume) :
    wavePair (fun X ↦ ∑ i ∈ s, F i X) R = ∑ i ∈ s, wavePair (F i) R := by
  rw [wavePair_symm,wavePair_sum hr hf,map_sum]
  exact sum_congr rfl fun i _ ↦ (wavePair_symm _ _).symm

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

theorem jet_element (hl : MemLp L 2 volume) (k : Config N) (a : Axis N) :
    wavePair L (A.jetView k a) =
      2 * testPair (character k) L (A.D a) +
        testPair ((component ℓ k a:ℂ) • (character k : FieldFn N)) L A.val := by
  have he : A.jetView k a = fun X ↦
      2 * ((character k : FieldFn N) * A.D a) X +
        (((component ℓ k a:ℂ) • (character k : FieldFn N)) * A.val) X := by
    funext X
    simp only [jetView,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,wavePair_add hl (((BoundedWave.phase k).lp (A.first a).lp).const_mul 2)
    (((BoundedWave.phase k).smul _).lp A.base.lp),wavePair_smul]
  rfl

theorem stress_element (hl : MemLp L 2 volume) (k : Config N) (a c : Axis N) :
    wavePair L (A.stressView k a c) =
      testPair (character k) L (A.H c a) +
        testPair ((component ℓ k a:ℂ) • (character k : FieldFn N)) L (A.D c) := by
  have he : A.stressView k a c = fun X ↦
      ((character k : FieldFn N) * A.H c a) X +
        (((component ℓ k a:ℂ) • (character k : FieldFn N)) * A.D c) X := by
    funext X
    simp only [stressView,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,wavePair_add hl ((BoundedWave.phase k).lp (A.second c a).lp)
    (((BoundedWave.phase k).smul _).lp (A.first c).lp)]
  rfl

theorem phase_rev (k : Config N) (X Y : FieldFn N) :
    conj (testPair (character (-k)) X Y) = testPair (character k) Y X := by
  rw [testPair_apply,← integral_conj,testPair_apply]
  simp only [map_mul,character_neg,Complex.conj_conj]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem jet_diff (hl : MemLp L 2 volume) (hr : MemLp R 2 volume) (k : Config N) (a : Axis N) :
    wavePair L (A.jetView k a) - wavePair (B.jetView (-k) a) R =
      A.firstForm B a (character k) ((component ℓ k a:ℂ) • (character k : FieldFn N)) L R := by
  rw [A.jet_element hl,wavePair_symm R,B.jet_element hr]
  simp only [firstForm,testPair_smul,map_add,map_mul,map_ofNat,map_neg,Complex.conj_ofReal,
    phase_rev,component_opp,Complex.ofReal_neg]
  ring

theorem stress_diff (hl : MemLp L 2 volume) (hr : MemLp R 2 volume)
    (k : Config N) (a c : Axis N) :
    wavePair L (A.stressView k a c) - wavePair (B.stressView (-k) c a) R =
      A.secondForm B a c (character k) ((component ℓ k a:ℂ) • (character k : FieldFn N))
        ((component ℓ k c:ℂ) • (character k : FieldFn N)) L R := by
  rw [A.stress_element hl,wavePair_symm R,B.stress_element hr]
  simp only [secondForm,testPair_smul,map_add,map_mul,map_neg,Complex.conj_ofReal,
    phase_rev,component_opp,Complex.ofReal_neg]
  ring

end WaveFrame

end CoulombBEC
