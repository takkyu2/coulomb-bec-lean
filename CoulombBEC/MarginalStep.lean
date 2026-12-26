module

public import CoulombBEC.MarginalTrace

/-!
# Closing the one-label trace bound after averaging over all tagged momenta
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

variable {ι : Type} {b : Box} {ψ : Amp b.N} {I : Finset (Fin b.N)} {k : Fin b.N}
    {s : Finset ι} {u : ι → Config b.N} {C M : ℝ}

theorem shift_overlap (u : ι → Config b.N) (ψ : Amp b.N) (v : Config b.N) :
    overlapGram (fun i ↦ u i - v) ψ = overlapGram u ψ := by
  funext i j
  simp only [overlapGram,dot_move,sub_sub_sub_cancel_right]

theorem Ground.centered_trace (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hk : k ∉ I) (hc : DensityCap ψ I C) (hC : 0 ≤ C)
    (hi : Set.InjOn u ↑s) (hu : ∀ i ∈ s, carried (insert k I) (u i))
    (hm : ProbeCap ψ s u M) (hM : 0 ≤ M) (r : ℝ)
    (v : Config b.N) (hv : carried (insert k I) v) (c : ι → ℝ) :
    (2*r-fieldConstant) * mass (probe s u c ψ) ≤
      (M + 16 * ((I.card:ℝ)+1) * r^2 * C) *
        ∑ i ∈ s, c i^2 * packetSum b.side (insert k I) (u i - v) := by
  have hv' (i) (h : i ∈ s) := (hu i h).sub hv
  have hi' : Set.InjOn (fun i ↦ u i-v) ↑s := fun _ ha _ hb he ↦ hi ha hb (sub_left_inj.mp he)
  have hs := h.slice_bound hl hd hk hc hi' hv' r c
  conv_lhs at hs => rw [probe_shift,move_mass]
  rw [add_mul]
  refine hs.trans (add_le_add ((hm.shifted v).form_bound h c |>.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun i h ↦ mul_le_mul_of_nonneg_left
      (packetSum_free _ _ _ (hv' i h)) (sq_nonneg _)) hM
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (packetSum_one (b := b) _ _ (u i-v) (mem_insert_self k I)) (sq_nonneg _)) (by positivity)

def heatCost (n : ℕ) := exp (marginalCost n) * (n * packetFourth)

def traceGain (n : ℕ) := 1 + fieldConstant + heatCost n

def densityFactor (n : ℕ) := 16 * n * traceGain n ^ 2

theorem heatCost_nn (n : ℕ) : 0 ≤ heatCost n :=
  mul_nonneg (exp_pos _).le (mul_nonneg (Nat.cast_nonneg _) packetFourth_pos.le)

theorem gain_pos (n : ℕ) : 0 < traceGain n := by
  have := heatCost_nn n
  have := fieldConstant_pos
  unfold traceGain
  positivity

theorem factor_nn (n : ℕ) : 0 ≤ densityFactor n := by unfold densityFactor; positivity

theorem Ground.improve_trace (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hk : k ∉ I) (hc : DensityCap ψ I C) (hC : 0 ≤ C)
    (hi : Set.InjOn u ↑s) (hu : ∀ i ∈ s, carried (insert k I) (u i))
    (hm : ProbeCap ψ s u M) (hM : 0 ≤ M) :
    ProbeCap ψ s u ((M + densityFactor (I.card+1) * C) / 2) := by
  let n := I.card + 1
  let r := traceGain n
  let T := M + densityFactor n * C
  have hT : 0 ≤ T := add_nonneg hM (mul_nonneg (factor_nn _) hC)
  have hn : (insert k I).card = n := card_insert_of_notMem hk
  let A (i j : ι) := (2*r-fieldConstant) * overlapGram u ψ i j
  have ha (v) (hv : carried (insert k I) v) (c : ι → ℝ) :
      testGram s A c ≤ ∑ i ∈ s, c i^2 * (0 + T * packetSum b.side (insert k I) (u i-v)) := by
    have he := h.centered_trace hl hd hk hc hC hi hu hm hM r v hv c
    rw [← overlapGram_eq h.1] at he
    have ht : T = M + 16 * ((I.card:ℝ)+1) * r^2 * C := by
      simp only [T,densityFactor,r,n,Nat.cast_add,Nat.cast_one]
    rw [← ht] at he
    simpa only [testGram,A,mul_sum,zero_add,mul_left_comm,mul_assoc,mul_comm] using he
  intro c
  have hb := gram_masks_le hl s A _ u hT (fun _ ↦ 0) ha c
  have hz : 2*heatCost n ≤ 2*r-fieldConstant := by
    unfold r traceGain
    linarith [fieldConstant_pos]
  have ht := h.marginal_flow hl _ s hu c
  have he : testGram s (maskSet b.side 1 (insert k I) u A) c =
      (2*r-fieldConstant) * testGram s (maskSet b.side 1 (insert k I) u (overlapGram u ψ)) c := by
    simp only [testGram,maskSet,A,mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    ring
  rw [he,hn] at hb
  rw [hn] at ht
  have hg : 0 < 2*r-fieldConstant := by unfold r traceGain; linarith [heatCost_nn n,fieldConstant_pos]
  have ht' := mul_le_mul_of_nonneg_left ht hg.le
  have hy := mul_le_mul_of_nonneg_left hb (exp_pos (marginalCost n)).le
  have hx := mul_le_mul_of_nonneg_right hz (show 0 ≤ T * ∑ i ∈ s, c i ^ 2 from
    mul_nonneg hT (sum_nonneg fun _ _ ↦ sq_nonneg _))
  change mass (probe s u c ψ) ≤ T/2 * ∑ i ∈ s, c i ^ 2
  apply (mul_le_mul_iff_right₀ hg).mp
  simp only [zero_add,← sum_mul] at hy
  unfold heatCost at hx
  linear_combination ht' + hy + hx / 2

end CoulombBEC
