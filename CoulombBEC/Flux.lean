module

public import CoulombBEC.Channels

/-!
# Decomposition of the interaction at each prescribed nonzero transfer
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

namespace Band

variable {N : ℕ} {B : Band} {p r q : Wave}

def flux (B : Band) (N : ℕ) (p q : Wave) :=
  ∑ i : Fin N, ∑ j : Fin N, ∑' x : Config N,
    if i ≠ j ∧ x i = p then B.coeff x * B.coeff (x + transfer i j q) else 0

theorem sum_flux (B : Band) (N : ℕ) (q : Wave) :
    pairs (B.trial N) (B.trial N) q = ∑ p ∈ insert 0 B.modes, B.flux N p q := by
  unfold pairs flux
  rw [sum_comm (s := insert 0 B.modes)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm (s := insert 0 B.modes)]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h]
  rw [ite_eq_right h]
  let f (p : Wave) (x : Config N) := if i ≠ j ∧ x i = p
    then B.coeff x * B.coeff (x + transfer i j q) else 0
  have hs (p : Wave) (_ : p ∈ insert 0 B.modes) : Summable (f p) :=
    B.series _ fun _ hx ↦ by simp [f,hx]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : B.coeff x = 0
  · simp [f, trial, hx]
  have hm : x i ∈ insert 0 B.modes :=
    mem_insert.mpr (or_iff_not_imp_left.mpr ((active_of_ne hx).mem i))
  simp [f, h, hm, trial]

theorem flux_off (B : Band) (N : ℕ) (q : Wave) (hp : p ≠ 0) (hm : p ∉ B.modes) :
    B.flux N p q = 0 := by
  unfold flux
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  refine Eq.trans (b := ∑' _ : Config N, (0 : ℝ)) (tsum_congr fun x ↦ ?_) (by simp)
  split
  · rename_i h
    have hx : B.coeff x = 0 := by
      by_contra hn
      exact hm (h.2 ▸ (active_of_ne hn).mem i (h.2.symm ▸ hp))
    rw [hx, zero_mul]
  rfl

theorem flux_channels (B : Band) (N : ℕ) (p : Wave) (hq : q ≠ 0) :
    B.flux N p q = B.channel N p (p+q) q +
      if p+q = -p then 0 else B.twin N p (p+q) := by
  rw [← channel_twin]
  let f (i j : Fin N) (x : Config N) := B.coeff x * B.coeff (x + transfer i j q)
  have he (i j : Fin N) (x : Config N) (hij : i ≠ j) (hi : x i = p)
      (h : f i j x ≠ 0) : x j = p+q ∨ x j = -p := by
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp h
    have ha := balanced_pair_or_swap (active_of_ne hx).1 hij hq (active_of_ne hy).1
    rw [hi] at ha
    exact ha.imp_left Eq.symm
  split
  · rename_i hh
    rw [add_zero]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ tsum_congr fun x ↦ ?_
    by_cases hx : f i j x = 0
    · unfold f at hx
      simp [hx]
    by_cases h : i ≠ j ∧ x i = p
    · have hj := (he i j x h.1 h.2 hx).elim id (fun e ↦ e.trans hh.symm)
      simp [h.1,h.2,hj]
    simp only [← and_assoc, h, false_and, ite_false]
  rename_i hh
  unfold flux channel two
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hs (r : Wave) : Summable (fun x : Config N ↦ if i ≠ j ∧ x i = p ∧ x j = r
      then B.coeff x * B.coeff (x + transfer i j q) else 0) :=
    B.series _ fun _ hx ↦ by simp [hx]
  rw [← (hs _).tsum_add (hs _)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : f i j x = 0
  · unfold f at hx
    simp [hx]
  by_cases h : i ≠ j ∧ x i = p
  · rcases he i j x h.1 h.2 hx with e | e
    · simp [h.1,h.2,e,hh]
    simp [h.1,h.2,e,Ne.symm hh]
  simp only [← and_assoc, h, false_and, ite_false, add_zero]

end Band

end CoulombBEC
