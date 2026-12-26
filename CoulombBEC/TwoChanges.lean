module

public import CoulombBEC.AlignedChoices

/-!
# Only two labels can change the short-track counts in any one cell
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ v : ℝ} {j : PathGrid b τ} {x y : j.Tracks}
    {I S : Finset (Fin b.N)}

theorem supply_shift (hc : S.card ≤ 2) (he : ∀ i ∈ I, i ∉ S → y i = x i) :
    j.supply I x ≤ j.supply I y + 2 := by
  have h (a) (ha : a ∈ I) : j.retained (x a) ≤ j.retained (y a) +
      if a ∈ S then 1 else 0 := by
    by_cases hn : a ∈ S
    · rw [ite_eq_left hn]
      exact (flag_le _).trans (le_add_of_nonneg_left (flag_nn _))
    rw [ite_eq_right hn,add_zero,he a ha hn]
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_boole] at hh
  exact hh.trans (add_le_add le_rfl (by
    have hcard : (I.filter fun i ↦ i ∈ S).card ≤ 2 :=
      (card_le_card (fun _ hi ↦ (mem_filter.mp hi).2)).trans hc
    exact_mod_cast hcard))

variable {m : ℕ} [NeZero m] {R T : Seats (Fin b.N) m} {r : R.Pick} {s : T.Pick}
    {E : Finset (Fin m)}

def CloseRows (R T : Seats (Fin b.N) m) (r : R.Pick) (s : T.Pick)
    (S : Finset (Fin b.N)) (E : Finset (Fin m)) :=
  ∀ i ∉ E, R.take r i ∉ S ∧ T.take s i ∉ R.pool i

theorem two_changes (h : R.Aligned T) (hc : CloseRows R T r s S E)
    (ho : ∀ a ∉ (R.relay r).labels ∪ (T.relay s).labels, y a = x a)
    (hk : ∀ a ∈ (R.relay r).labels \ S, x a = y a) (i : Fin m) :
    j.supply (R.pool i) x ≤ j.supply (R.pool i) y + if i ∈ E then 2 else 0 := by
  by_cases he : i ∈ E
  · rw [ite_eq_left he]
    refine supply_shift (S:={R.take r i,T.take s i}) ((card_insert_le ..).trans (by simp)) ?_
    intro a ha hn
    apply ho
    rintro hu
    rcases mem_union.mp hu with h₁|h₂
    · exact hn (mem_insert.mpr (Or.inl ((R.self_aligned.unique ha h₁).symm)))
    exact hn (mem_insert.mpr (Or.inr (mem_singleton.mpr (h.unique ha h₂).symm)))
  rw [ite_eq_right he,add_zero]
  apply le_of_eq
  unfold supply
  refine sum_congr rfl ?_
  intro a ha
  have hh : x a = y a := by
    by_cases hr : a ∈ (R.relay r).labels
    · exact hk a (mem_sdiff.mpr ⟨hr,(R.self_aligned.unique ha hr) ▸ (hc i he).1⟩)
    apply Eq.symm
    apply ho
    intro hu
    have hg := h.unique ha ((mem_union.mp hu).resolve_left hr)
    exact (hc i he).2 (hg.symm ▸ ha)
  rw [hh]

end PathGrid

end CoulombBEC
