module

public import CoulombBEC.TouchedEdges

/-!
# The excitation energy is paid just once in the joint charge bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {E : ℝ} {s : Finset (Config b.N)} {f : Amp b.N}

theorem Bottom.touched_core (h : Bottom b E) (hl : 1 ≤ b.side) (I : Finset (Fin b.N))
    (hf : OnCore s f) :
    touched s b.side I f / (8*b.N) ≤
      form b.side f - (E - I.card * (packetCost + 1/2)) * mass f := by
  induction I using Finset.induction_on generalizing s f with
  | empty =>
    simpa [touched,sub_nonneg] using h f (hf.domain b.side)
  | @insert k I hk ih =>
    let g := measured b.side 1 k f
    let a := E - I.card * (packetCost + 1/2)
    obtain ⟨K,hK,hK'⟩ := hf.trial_average hl k
    have hv := hf.interaction_sum b.side_pos one_pos k
    have hm := (hf.mass_average b.side_pos k).mul_left a
    have hd := (untouched_sum (s := s) (f := f) b.side_pos I k).div_const (8*b.N)
    have hn : 0 < 8 * (b.N:ℝ) := mul_pos (by norm_num) b.num_pos
    have hu (c : Wave) : untouchedBy s b.side I k (g c) / (8*b.N) + a * mass (g c) ≤
        trialEnergy s b.side k f c + interaction (green b.side) (g c) (g c) := by
      have hg := hf.measured b.side 1 k c
      have ht := ih (hg.moved (kick k (recenter c)))
      rw [form,kinetic_recenter _ _ hf,interaction_move,sub_self,move_zero,
        ← dot_self,dot_move,sub_self,move_zero,dot_self,hg.touched_move] at ht
      exact add_le_of_le_sub_right
        ((div_le_div_of_nonneg_right (touched_sub b.side_pos I k) hn.le).trans ht)
    have he := (hd.add hm).summable.tsum_le_tsum hu (hK.add hv).summable
    rw [(hd.add hm).tsum_eq,(hK.add hv).tsum_eq] at he
    have hz := partitionZ_pos b.side_pos one_pos
    have ha := mul_le_mul_of_nonneg_left (hf.charge_measured b.side_pos k) hz.le
    have hu' : 0 ≤ labelKinetic b.side k f :=
      tsum_nonneg fun x ↦ mul_nonneg (energy_nonneg _ _) (sq_nonneg _)
    rw [hf.touched_insert,add_div,show 2*charge s b.side k f / (8*b.N) =
        charge s b.side k f / (4*b.N) by ring,
      card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one,form]
    apply (mul_le_mul_iff_right₀ hz).mp
    unfold a at he
    rw [mul_div_assoc] at he
    linear_combination he + hK' + ha + mul_nonneg hz.le hu'

theorem Bottom.charge_joint (h : Bottom b E) (hl : 1 ≤ b.side) (I : Finset (Fin b.N))
    (hf : OnCore s f) :
    ∑ i ∈ I, charge s b.side i f ≤ 8*b.N *
      (shiftForm b.side E f f + I.card * (packetCost + 1/2) * mass f) := by
  refine (charge_le_touched b.side_pos I).trans ?_
  rw [mul_comm (8*(b.N:ℝ)),← div_le_iff₀ (mul_pos (by norm_num) b.num_pos),shiftForm_diag]
  exact (h.touched_core hl I hf).trans_eq (by ring)

end CoulombBEC
