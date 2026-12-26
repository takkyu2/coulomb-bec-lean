module

public import CoulombBEC.Dominated
public import CoulombBEC.Expansion

/-!
# Sesquilinear algebra of physical matrix elements on a probability torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ι : Type*} {F G H : FieldFn N}

theorem wavePair_symm (F G : FieldFn N) : wavePair G F = conj (wavePair F G) := by
  rw [wavePair,wavePair,← integral_conj]
  simp only [map_mul,Complex.conj_conj,mul_comm]

theorem wavePair_smul (F G : FieldFn N) (c : ℂ) :
    wavePair G (fun X ↦ c * F X) = c * wavePair G F := by
  unfold wavePair
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem wavePair_add (hg : MemLp G 2 volume) (hf : MemLp F 2 volume) (hh : MemLp H 2 volume) :
    wavePair G (fun X ↦ F X + H X) = wavePair G F + wavePair G H := by
  simp only [wavePair,mul_add]
  exact integral_add ((conjugate_lp hg).integrable_mul hf) ((conjugate_lp hg).integrable_mul hh)

theorem wavePair_sub (hg : MemLp G 2 volume) (hf : MemLp F 2 volume) (hh : MemLp H 2 volume) :
    wavePair G (fun X ↦ F X - H X) = wavePair G F - wavePair G H := by
  simp only [wavePair,mul_sub]
  exact integral_sub ((conjugate_lp hg).integrable_mul hf) ((conjugate_lp hg).integrable_mul hh)

theorem wavePair_sum (hg : MemLp G 2 volume) {s : Finset ι} {A : ι → FieldFn N}
    (ha : ∀ i ∈ s, MemLp (A i) 2 volume) :
    wavePair G (fun X ↦ ∑ i ∈ s, A i X) = ∑ i ∈ s, wavePair G (A i) := by
  simp only [wavePair,mul_sum]
  exact integral_finsetSum s fun i hi ↦ (conjugate_lp hg).integrable_mul (ha i hi)

theorem wavePair_zero {F : FieldFn N} (hf : MemLp F 2 volume)
    (h : ∀ {g : Amp N} {G : FieldFn N}, RealWave G g → wavePair G F = 0) :
    F =ᵐ[volume] 0 := by
  apply fc_unique hf (MemLp.zero ..)
  funext k
  have hu : RealWave (character k) (fun x ↦ if x = k then 1 else 0) := by
    refine ⟨character_L2 k,?_⟩
    intro x
    simp only [fc,← character_add,character_integral,neg_add_eq_zero]
    split <;> simp
  simpa only [wavePair,fc,character_neg,Pi.zero_apply,mul_zero,integral_zero] using h hu

end CoulombBEC
