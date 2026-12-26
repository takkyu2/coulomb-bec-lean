module

public import CoulombBEC.PacketFourth
public import CoulombBEC.Marginal

/-!
# Trading arbitrary shifted momentum weights for constants after heat smoothing
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ι : Type*} {N : ℕ} {ℓ T : ℝ}

theorem gram_mask_le (hℓ : 1 ≤ ℓ) (s : Finset ι) (A : ι → ι → ℝ)
    (u : ι → Wave) (hT : 0 ≤ T) (r : ι → ℝ)
    (h : ∀ (q : Wave) (c : ι → ℝ),
      testGram s A c ≤ ∑ i ∈ s, c i^2 * (r i + T * packetWeight ℓ (u i - q)))
    (c : ι → ℝ) :
    testGram s (maskGram ℓ 1 u A) c ≤ ∑ i ∈ s, c i^2 * (r i + T * packetFourth) := by
  have hl := zero_lt_one.trans_le hℓ
  have ht := gram_average hl one_pos s A u c
  choose R hr hu using packet_weight_average hℓ
  have hz (i : ι) : HasSum
      (fun p ↦ (c i * packet ℓ 1 (u i) p)^2 *
        (r i + T * packetWeight ℓ (u i - recenter p)))
      (c i^2 * (r i * partitionZ ℓ 1 + T * R (u i))) := by
    refine ((((packet_mass hl one_pos (u i)).mul_left (r i)).add
      ((hr (u i)).mul_left T)).mul_left (c i^2)).congr_fun fun p ↦ ?_
    ring
  have hh := hasSum_sum (s := s) fun i _ ↦ hz i
  have he := ht.summable.tsum_le_tsum
    (fun p ↦ h (recenter p) (fun i ↦ c i * packet ℓ 1 (u i) p)) hh.summable
  rw [ht.tsum_eq,hh.tsum_eq] at he
  apply (mul_le_mul_iff_left₀ (partitionZ_pos hl one_pos)).mp
  rw [sum_mul]
  refine he.trans (sum_le_sum fun i _ ↦ ?_)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hu (u i)) hT)) (sq_nonneg (c i))).trans_eq
      (by ring)

def packetSum (ℓ : ℝ) (I : Finset (Fin N)) (v : Config N) :=
  ∑ j ∈ I, packetWeight ℓ (v j)

theorem gram_masks_le (hℓ : 1 ≤ ℓ) (s : Finset ι) (A : ι → ι → ℝ)
    (I : Finset (Fin N)) (u : ι → Config N) (hT : 0 ≤ T) (r : ι → ℝ)
    (h : ∀ v, carried I v → ∀ (c : ι → ℝ),
      testGram s A c ≤ ∑ i ∈ s, c i^2 * (r i + T * packetSum ℓ I (u i - v))) :
    ∀ c, testGram s (maskSet ℓ 1 I u A) c ≤
      ∑ i ∈ s, c i^2 * (r i + T * (I.card * packetFourth)) := by
  induction I using Finset.induction_on generalizing A r with
  | empty =>
    have hv : carried (∅ : Finset (Fin N)) 0 := by intro i hi; rfl
    simpa [testGram,maskSet,packetSum] using h _ hv
  | @insert k I hk ih =>
    have he : maskSet ℓ 1 (insert k I) u A =
        maskSet ℓ 1 I u (maskGram ℓ 1 (fun i ↦ u i k) A) := by
      rw [mask_insert hk]
      funext i j
      simp only [maskSet,maskGram]
      ring
    rw [he]
    have hb (v : Config N) (hv : carried I v) (c : ι → ℝ) :
        testGram s (maskGram ℓ 1 (fun i ↦ u i k) A) c ≤
        ∑ i ∈ s, c i^2 * ((r i + T * packetFourth) + T * packetSum ℓ I (u i - v)) := by
      let R i := r i + T * packetSum ℓ I (u i-v)
      refine (gram_mask_le hℓ s A (fun i ↦ u i k) hT R ?_ c).trans_eq ?_
      · intro q a
        have hg : carried (insert k I) (v + kick k q) := by
          intro j hj
          simp only [mem_insert,not_or] at hj
          rw [Pi.add_apply,hv j hj.2,kick_other hj.1,add_zero]
        refine (h _ hg a).trans_eq (sum_congr rfl fun i _ ↦ ?_)
        have hh : packetSum ℓ (insert k I) (u i - (v + kick k q)) =
            packetWeight ℓ (u i k - q) + packetSum ℓ I (u i-v) := by
          rw [packetSum,sum_insert hk,Pi.sub_apply,Pi.add_apply,hv k hk,zero_add,kick_same]
          exact congrArg (_ + ·) (sum_congr rfl fun j hj ↦ by
            rw [Pi.sub_apply,Pi.add_apply,kick_other (ne_of_mem_of_not_mem hj hk),add_zero,
              Pi.sub_apply])
        rw [hh]
        unfold R
        ring
      · refine sum_congr rfl fun i _ ↦ ?_
        unfold R
        ring
    intro c
    refine (ih _ _ hb c).trans_eq (sum_congr rfl fun i _ ↦ ?_)
    rw [card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one]
    ring

end CoulombBEC
