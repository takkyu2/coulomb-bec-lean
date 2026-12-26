module

public import CoulombBEC.FieldAmplitude
public import CoulombBEC.RegionalEstimate

/-!
# Finite search for an occupied probe in a populated region
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {R : ℝ} {w : Finset Space}

structure ProbeCover (R : ℝ) (w : Finset Space) : Prop where
  zero : (0:Space) ∈ w
  size : ∀ v ∈ w, ‖v‖ ≤ R
  dense : ∀ v : Space, ‖v‖ ≤ R → ∃ y ∈ w, ‖v-y‖ ≤ 1/16

theorem cover_exists (hr : 0 ≤ R) : ∃ w, ProbeCover R w := by
  classical
  obtain ⟨s,hs,hf,hc⟩ := (isCompact_closedBall (0:Space) R).finite_cover_balls
    (by norm_num : (0:ℝ) < 1/16)
  refine ⟨insert 0 hf.toFinset, mem_insert_self ..,fun y hy ↦ ?_,fun x hx ↦ ?_⟩
  · rcases mem_insert.mp hy with rfl|hy
    · simpa using hr
    simpa only [Metric.mem_closedBall,dist_zero_right] using hs (hf.mem_toFinset.mp hy)
  have hx' : x ∈ Metric.closedBall (0:Space) R := by
    rwa [Metric.mem_closedBall,dist_zero_right]
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hc hx')
  obtain ⟨hys,ht⟩ := Set.mem_iUnion.mp hy
  rw [Metric.mem_ball,dist_eq_norm] at ht
  exact ⟨y,mem_insert_of_mem (hf.mem_toFinset.mpr hys),ht.le⟩

theorem ProbeCover.bound (hw : ProbeCover R w) (hl : 1 < b.side/2)
    (z : Site) (X : Torus b.N) :
    localHits b R z X ≤ ∑ y ∈ w, pocketCount b (z + shiftBy b.side y) X := by
  unfold localHits pocketCount
  rw [sum_comm (s:=w)]
  refine sum_le_sum fun i _ ↦ ?_
  unfold reached
  split
  · rename_i hx
    let v := siteLift b.side (site X i-z)
    obtain ⟨y,hy,hxy⟩ := hw.dense v (by rw [show ‖v‖ = _ from lift_norm b.side_pos _]; exact hx)
    have he : site X i - (z + shiftBy b.side y) = shiftBy b.side (v-y) := by
      rw [shiftBy_sub,show shiftBy b.side v = _ from lift_shift b.side_pos _,sub_add_eq_sub_sub]
    refine le_trans ?_ (single_le_sum (f:=fun y ↦ sampleBump b.side (1/8) i
      (z + shiftBy b.side y) X ^ 2) (fun _ _ ↦ sq_nonneg _) hy)
    rw [sampleBump,ballBump,he,cut_one (by norm_num) (radius_nn b.side_pos _)
      (by rw [radius_shiftBy b.side_pos (by linarith)]; linarith),one_pow]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

def probePart (p : Pricing) (R : ℝ) (w : Finset Space) := deficitRate p R / w.card

theorem ProbeCover.part_pos (hw : ProbeCover R w) (hr : 0 < R) (p : Pricing) :
    0 < probePart p R w := by
  have hn : 0 < w.card := card_pos.mpr ⟨_,hw.zero⟩
  exact div_pos (deficitRate_pos p hr) (by positivity)

theorem ProbeCover.occupied (hw : ProbeCover R w) (hl : 1 < b.side/2)
    {p : Pricing} {z : Site} {X : Torus b.N}
    (hm : deficitRate p R*b.density < localHits b R z X) :
    ∃ y ∈ w, probePart p R w*b.density ≤ pocketCount b (z + shiftBy b.side y) X := by
  have hn : 0 < w.card := card_pos.mpr ⟨_,hw.zero⟩
  by_contra! hc
  have he := hm.trans_le ((hw.bound hl z X).trans (sum_le_sum fun y hy ↦ (hc y hy).le))
  rw [sum_const,nsmul_eq_mul,probePart,← mul_assoc,mul_div_cancel₀ _ (by positivity)] at he
  exact (lt_irrefl _ he)

end CoulombBEC
