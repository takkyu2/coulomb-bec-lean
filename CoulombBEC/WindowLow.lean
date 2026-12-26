module

public import CoulombBEC.WindowMass
public import CoulombBEC.TightDepletion

/-!
# Translation of averaged one-label waves detects infrared occupation, including the first shell
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {μ : Measure Site} [IsProbabilityMeasure μ]
    {F : FieldFn N} {f : Amp N} {n : ℕ} {ℓ u W M : ℝ}

def windowTransfer (μ : Measure Site) (F : FieldFn N) (r : Site) :=
  ∑ i, normSq (windowChange μ F r i)

theorem RealWave.transfer_sum (h : RealWave F f) (r : Site) :
    HasSum (fun k ↦ windowCost μ r k * occupation f k) (windowTransfer μ F r) := by
  have ht := hasSum_sum (s := univ) fun i _ ↦ h.window_sum (μ := μ) r i
  simp only [← sum_mul] at ht
  simpa only [ht.tsum_eq,windowTransfer] using weighted_occupation
    (f := windowCost μ r) (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) ht.summable

theorem RealWave.transfer_low (h : RealWave F f) (hl : 0 < ℓ) (hn : 96 ≤ n)
    (hu : 0 < u) (hs : W*u ≤ 1/2) (hg : u ≤ n * mesh ℓ)
    (hw : ∀ᵐ z ∂μ, siteRadius ℓ z ≤ W)
    (hc : ∀ i r, r ≤ n/24 → windowTransfer μ F (slabOffset n i r) ≤ M) :
    Low (energy ℓ) (outside f) (u^2) (24576 * M) := by
  intro s ht
  have hh : ∑ k ∈ s.erase 0, outside f k = ∑ k ∈ s, outside f k := by
    by_cases h0 : (0:Wave) ∈ s
    · simpa using sum_erase_add s (outside f) h0
    rw [erase_eq_of_notMem h0]
  rw [← hh]
  have he (k : Wave) (hk : k ∈ s.erase 0) : ∃ i, k i ≠ 0 ∧ |k i| < (n:ℤ) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (mem_erase.mp hk).1
    exact ⟨i,hi,low_component hl hg (ht k (mem_erase.mp hk).2) i hu⟩
  refine (slab_detection hn (fun k _ ↦ outside_nonneg f k) he (C := 2*M) ?_).trans_eq (by ring)
  intro i r hr
  let z := slabOffset n i r
  have hf := h.transfer_sum (μ := μ) z
  have hp : (∑ k ∈ s.erase 0, windowCost μ z k * occupation f k) ≤
      ∑' k, windowCost μ z k * occupation f k := hf.summable.sum_le_tsum (s.erase 0) (fun k _ ↦ mul_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (occupation_nonneg _ _))
  rw [hf.tsum_eq] at hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.trans (hc i r hr)) zero_le_two)
  rw [slabCost,mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have ha := windowHat_lower hl hw hu hs (ht k (mem_erase.mp hk).2)
  have hb : 1 ≤ 4 * ‖windowHat μ k‖^2 := by nlinarith only [ha]
  rw [outside,ite_eq_right (mem_erase.mp hk).1,← slab_phase,← waveCos_eq,
    windowCost,chord_identity]
  have hh := mul_le_mul_of_nonneg_right hb (mul_nonneg (occupation_nonneg f k) (one_cos_nn z k))
  change occupation f k * (1 - waveCos z k) ≤ _
  dsimp only [z] at *
  linarith only [hh]

end CoulombBEC
