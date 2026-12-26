module

public import CoulombBEC.DifferenceQuotient

/-!
# Contractions of the position field at the full quadratic-form level
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {F G H : FieldFn N}

def FiniteEnergy (ℓ : ℝ) (F : FieldFn N) :=
  MemLp F 2 volume ∧ Summable (fun k ↦ free ℓ k * ‖fc F k‖ ^ 2)

def positionKinetic (ℓ : ℝ) (F : FieldFn N) :=
  ∑' k, free ℓ k * ‖fc F k‖ ^ 2

theorem positionKinetic_nn (ℓ : ℝ) (F : FieldFn N) : 0 ≤ positionKinetic ℓ F :=
  tsum_nonneg fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)

theorem FiniteEnergy.bound (hF : FiniteEnergy ℓ F) (t : ℝ) :
    diffEnergy ℓ t F ≤ positionKinetic ℓ F := by
  rw [← (diffEnergy_sum ℓ t hF.1).tsum_eq]
  exact (diffEnergy_sum ℓ t hF.1).summable.tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right (diffCostAt_le ℓ t k) (sq_nonneg _)) hF.2

theorem normSq_int (hf : MemLp F 2 volume) : Integrable (fun x ↦ ‖F x‖ ^ 2) := by
  simpa using (hf.integrable_norm_rpow (by norm_num) (by norm_num))

theorem differences_le (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (hH : MemLp H 2 volume)
    (hc : ∀ x y, ‖G x - G y‖ ^ 2 + ‖H x - H y‖ ^ 2 ≤ ‖F x - F y‖ ^ 2)
    (ℓ t : ℝ) :
    diffEnergy ℓ t G + diffEnergy ℓ t H ≤ diffEnergy ℓ t F := by
  rw [diffEnergy, diffEnergy, diffEnergy, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hd {U : FieldFn N} (hu : MemLp U 2 volume) :
      Integrable (fun x ↦ ‖U (x + displacement ℓ t i) - U x‖ ^ 2) :=
    normSq_int ((translate_norm hu (displacement ℓ t i)).sub hu)
  rw [normSq, normSq, normSq, ← integral_add (hd hG) (hd hH)]
  exact integral_mono ((hd hG).add (hd hH)) (hd hF) (fun x ↦ hc _ _)

theorem contraction (hF : FiniteEnergy ℓ F) (hG : MemLp G 2 volume) (hH : MemLp H 2 volume)
    (hc : ∀ x y, ‖G x - G y‖ ^ 2 + ‖H x - H y‖ ^ 2 ≤ ‖F x - F y‖ ^ 2) :
    FiniteEnergy ℓ G ∧ FiniteEnergy ℓ H ∧
      positionKinetic ℓ G + positionKinetic ℓ H ≤ positionKinetic ℓ F := by
  let A (U : FieldFn N) (k : Config N) := free ℓ k * ‖fc U k‖ ^ 2
  have hA (U : FieldFn N) (k : Config N) : 0 ≤ A U k :=
    mul_nonneg (free_nonneg _ _) (sq_nonneg _)
  have hb (s : Finset (Config N)) :
      ∑ k ∈ s, (A G k + A H k) ≤ positionKinetic ℓ F := by
    have ht : Tendsto (fun t ↦ ∑ k ∈ s, (diffCostAt ℓ t k * ‖fc G k‖ ^ 2 +
        diffCostAt ℓ t k * ‖fc H k‖ ^ 2)) (𝓝[≠] 0) (𝓝 (∑ k ∈ s, (A G k + A H k))) :=
      tendsto_finsetSum _ fun k _ ↦
        ((diffCostAt_limit ℓ k).mul_const _).add ((diffCostAt_limit ℓ k).mul_const _)
    refine le_of_tendsto ht (Eventually.of_forall fun t ↦ ?_)
    have h1 {U : FieldFn N} (h : MemLp U 2 volume) :
        ∑ k ∈ s, diffCostAt ℓ t k * ‖fc U k‖ ^ 2 ≤ diffEnergy ℓ t U :=
      ((diffEnergy_sum ℓ t h).summable.sum_le_tsum s
        (fun _ _ ↦ mul_nonneg (diffCostAt_nn _ _ _) (sq_nonneg _))).trans_eq
        (diffEnergy_sum ℓ t h).tsum_eq
    rw [sum_add_distrib]
    exact (add_le_add (h1 hG) (h1 hH)).trans
      ((differences_le hF.1 hG hH hc ℓ t).trans (hF.bound t))
  have hs := summable_of_sum_le (fun k ↦ add_nonneg (hA G k) (hA H k)) hb
  have hg := hs.of_nonneg_of_le (hA G) (fun k ↦ le_add_of_nonneg_right (hA H k))
  have hh := hs.of_nonneg_of_le (hA H) (fun k ↦ le_add_of_nonneg_left (hA G k))
  exact ⟨⟨hG,hg⟩,⟨hH,hh⟩,(hg.tsum_add hh).symm.trans_le
    (Real.tsum_le_of_sum_le (fun k ↦ add_nonneg (hA G k) (hA H k)) hb)⟩

end CoulombBEC
