module

public import CoulombBEC.PathDominated

/-!
# Set integral limits for point-potential path weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {n : ℕ} {F : FieldFn b.N} {s E ρ : ℝ}

theorem endPair_nn (F : FieldFn b.N) (X : History b.N n) :
    0 ≤ endPair F X := mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem capKernel_eventual (b : Box) (E s : ℝ) :
    ∀ᵐ X : History b.N n, ∀ᶠ ρ in 𝓝[>] (0:ℝ), cappedKernel b E s ρ X = pointKernel b E s X := by
  have ha := eventually_all.mpr fun i : Fin (n+2) ↦
    (time_sample b.N i).quasiMeasurePreserving.ae (clearance_ae b.side_pos)
  filter_upwards [ha] with X hX
  have ht : Tendsto (fun r : ℝ ↦ r/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).div_const 2
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact half_pos hr
  filter_upwards [eventually_all.mpr fun i ↦ ht.eventually (Clearance.eventually (hX i))]
    with r hr
  unfold cappedKernel pointKernel historyKernel
  congr 1
  exact prod_congr rfl fun i _ ↦ by rw [capWeight,boltzWeight,cappedEnergy_match (hr i.castSucc.succ)]

theorem capDensity_limit (hl : 1 < b.side/2) (E : ℝ) (hs : 0 < s)
    (hF : MemLp F 2 volume) (A : Set (History b.N n)) :
    Tendsto (fun r ↦ ∫ X in A, cappedKernel b E s r X * endPair F X) (𝓝[>] 0)
      (𝓝 (∫ X in A, pointKernel b E s X * endPair F X)) := by
  obtain ⟨M,_,hM⟩ := capKernel_major hl E hs n
  refine tendsto_integral_filter_of_dominated_convergence (fun X ↦ M * endPair F X) ?_
    (Eventually.of_forall fun r ↦ ae_of_all _ fun X ↦ ?_)
    ((endPair_int hF).const_mul M).integrableOn ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((cappedKernel_cont b E hs hr).aestronglyMeasurable.mul
      (endPair_int hF).aestronglyMeasurable).restrict
  · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (capKernel_nn b E r hs X) (endPair_nn F X))]
    exact mul_le_mul_of_nonneg_right (hM r X) (endPair_nn F X)
  · filter_upwards [ae_restrict_of_ae (capKernel_eventual b E s)] with X hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ hr ↦ congrArg (· * endPair F X) hr.symm)

end CoulombBEC
