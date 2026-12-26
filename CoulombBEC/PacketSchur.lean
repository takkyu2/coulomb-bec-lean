module

public import CoulombBEC.PacketWidth

/-!
# Schur multiplication of a finite quadratic estimate by a Gaussian
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

variable {ι : Type*} {N : ℕ} {ℓ t : ℝ}

def testGram (s : Finset ι) (A : ι → ι → ℝ) (c : ι → ℝ) :=
  ∑ i ∈ s, ∑ j ∈ s, c i * c j * A i j

def maskGram (ℓ t : ℝ) (u : ι → Wave) (A : ι → ι → ℝ) :=
  fun i j ↦ A i j * heat ℓ t (u j - u i)

theorem gram_average (hℓ : 0 < ℓ) (ht : 0 < t) (s : Finset ι) (A : ι → ι → ℝ)
    (u : ι → Wave) (c : ι → ℝ) :
    HasSum (fun p ↦ testGram s A (fun i ↦ c i * packet ℓ t (u i) p))
      (testGram s (maskGram ℓ t u A) c * partitionZ ℓ t) := by
  have hh (i j : ι) : HasSum
      (fun p ↦ c i * packet ℓ t (u i) p * (c j * packet ℓ t (u j) p) * A i j)
      (c i * c j * maskGram ℓ t u A i j * partitionZ ℓ t) := by
    convert (packet_overlap hℓ ht (u i) (u j)).mul_left (c i*c j*A i j) using 1
    · funext p
      ring
    · unfold maskGram
      ring
  simp only [testGram,sum_mul]
  exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ hh i j

theorem gram_mask_pos (hℓ : 0 < ℓ) (ht : 0 < t) (s : Finset ι)
    (A : ι → ι → ℝ) (u : ι → Wave)
    (hA : ∀ c, 0 ≤ testGram s A c) (c : ι → ℝ) :
    0 ≤ testGram s (maskGram ℓ t u A) c := by
  apply nonneg_of_mul_nonneg_left _ (partitionZ_pos hℓ ht)
  rw [← (gram_average hℓ ht s A u c).tsum_eq]
  exact tsum_nonneg fun _ ↦ hA _

def maskSet (ℓ t : ℝ) (I : Finset (Fin N)) (u : ι → Config N) (A : ι → ι → ℝ) :=
  fun i j ↦ A i j * exp (-t * ∑ k ∈ I, energy ℓ (u j k - u i k))

theorem mask_insert {k : Fin N} {I : Finset (Fin N)} (hk : k ∉ I)
    (ℓ t : ℝ) (u : ι → Config N) (A : ι → ι → ℝ) :
    maskSet ℓ t (insert k I) u A =
      maskGram ℓ t (fun i ↦ u i k) (maskSet ℓ t I u A) := by
  funext i j
  simp only [maskSet,maskGram,heat,sum_insert hk,mul_add,exp_add]
  ring

theorem maskSet_pos (hℓ : 0 < ℓ) (ht : 0 < t) (s : Finset ι) (I : Finset (Fin N))
    (u : ι → Config N) (A : ι → ι → ℝ) (hA : ∀ c, 0 ≤ testGram s A c) :
    ∀ c, 0 ≤ testGram s (maskSet ℓ t I u A) c := by
  induction I using Finset.induction_on with
  | empty => simpa [testGram,maskSet] using hA
  | @insert k I hk ih =>
    rw [mask_insert hk]
    exact gram_mask_pos hℓ ht s _ _ ih

end CoulombBEC
