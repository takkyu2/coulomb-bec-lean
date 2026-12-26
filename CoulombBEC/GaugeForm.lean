module

public import CoulombBEC.GaugeStep

/-!
# An energy estimate for the modulus, before either component is made small
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {F G H : FieldFn N} {f g : Amp N}

theorem energy_by_differences (hH : MemLp H 2 volume) (ℓ : ℝ)
    {a : ℝ → ℝ} {K : ℝ} (h : ∀ t, 0 < t → diffEnergy ℓ t H ≤ a t)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 K)) :
    FiniteEnergy ℓ H ∧ positionKinetic ℓ H ≤ K := by
  have hh (s : Finset (Config N)) :
      ∑ k ∈ s, free ℓ k * ‖fc H k‖^2 ≤ K := by
    have ht : Tendsto (fun t ↦ ∑ k ∈ s, diffCostAt ℓ t k * ‖fc H k‖^2) (𝓝[>] 0)
        (𝓝 (∑ k ∈ s, free ℓ k * ‖fc H k‖^2)) :=
      (tendsto_finsetSum _ fun k _ ↦ ((diffCostAt_limit ℓ k).mul_const _)).mono_left
        (nhdsGT_le_nhdsNE 0)
    refine le_of_tendsto_of_tendsto ht ha ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hd := diffEnergy_sum ℓ t hH
    exact ((hd.summable.sum_le_tsum s
      (fun k _ ↦ mul_nonneg (diffCostAt_nn ℓ t k) (sq_nonneg _))).trans_eq hd.tsum_eq).trans
        (h t ht)
  have hn (k : Config N) : 0 ≤ free ℓ k * ‖fc H k‖^2 :=
    mul_nonneg (free_nonneg _ _) (sq_nonneg _)
  exact ⟨⟨hH,summable_of_sum_le hn hh⟩,Real.tsum_le_of_sum_le hn hh⟩

def gaugeCost (ℓ : ℝ) (f g : Amp N) (v w : Axis N → Amp N) :=
  ∑ i, (mass (momentum ℓ i f - v i) + mass (momentum ℓ i g - w i))

theorem radial_energy {U : Axis N → FieldFn N} {v w : Axis N → Amp N}
    (hf : Domain ℓ f) (hg : Domain ℓ g)
    (hF : RealWave F f) (hG : RealWave G g)
    (hu : ∀ i, ∃ C : ℝ, ∀ X, ‖U i X‖ ≤ C)
    (hv : ∀ i, Square (v i)) (hw : ∀ i, Square (w i))
    (hV : ∀ i, RealWave (fun X ↦ conj (U i X) * G X) (v i))
    (hW : ∀ i, RealWave (fun X ↦ U i X * F X) (w i)) :
    FiniteEnergy ℓ (radialField F G) ∧ positionKinetic ℓ (radialField F G) ≤
      gaugeCost ℓ f g v w := by
  choose C hC using hu
  refine energy_by_differences (radial_lp hF.lp hG.lp) ℓ ?_
    (tendsto_finsetSum _ fun i _ ↦ twisted_limit hf hg (hv i) (hw i) hF hG (hV i) (hW i) i (C i))
  exact fun t ht ↦ sum_le_sum fun i _ ↦ radial_step_int hF.lp hG.lp (hV i).lp
    (hW i).lp (hC i) ℓ i ht

end CoulombBEC
