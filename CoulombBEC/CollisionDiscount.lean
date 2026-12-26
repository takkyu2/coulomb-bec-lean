module

public import CoulombBEC.TwoChanges

/-!
# Accounting for all short indicators and for the previous label when the tags coincide
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ v : ℝ} {j : PathGrid b τ} {x y z : j.Tracks}
    {m : ℕ} [NeZero m] {R T : Seats (Fin b.N) m} {r : R.Pick} {s : T.Pick}
    {E F : Finset (Fin m)} {S : Finset (Fin b.N)} {P : j.Pairing}

def tagFactor (j : PathGrid b τ) (R T : Seats (Fin b.N) m) (H : Finset (Fin m)) (x : j.Tracks) :=
  if R.tag ≠ T.tag ∧ H = ∅ then j.retained (x R.tag) * j.retained (x T.tag) else 1

omit [NeZero m] in
theorem tagFactor_nn (R T : Seats (Fin b.N) m) (H : Finset (Fin m)) (x : j.Tracks) :
    0 ≤ j.tagFactor R T H x := by
  unfold tagFactor
  split
  · exact mul_nonneg (flag_nn _) (flag_nn _)
  exact zero_le_one

omit [NeZero m] in
theorem tagFactor_le (R T : Seats (Fin b.N) m) (H : Finset (Fin m)) (x : j.Tracks) :
    j.tagFactor R T H x ≤ 1 := by
  unfold tagFactor
  split
  · exact (mul_le_of_le_one_right (flag_nn _) (flag_le _)).trans (flag_le _)
  exact le_rfl

namespace Pairing

structure Selected (P : j.Pairing) (R T : Seats (Fin b.N) m) (r : R.Pick) (s : T.Pick) : Prop where
  aligned : R.Aligned T
  one : P.one = R.relay r
  two : P.two = T.relay s

theorem Selected.labels (h : P.Selected R T r s) :
    P.labels = (R.relay r).labels ∪ (T.relay s).labels := by rw [Pairing.labels,h.one,h.two]

theorem Selected.tags (h : P.Selected R T r s) (hu : P.Spliced S y z x) :
    j.tagFactor R T (R.hits T r s) x = 1 := by
  unfold tagFactor
  split
  · rename_i he
    have hx := hu.back
    rw [h.labels,h.one,h.two,h.aligned.immaterial he.1 he.2] at hx
    have h₁ := hx R.tag (mem_union_left _ (R.relay r).member) (notMem_empty _)
    have h₂ := hx T.tag (mem_union_right _ (T.relay s).member) (notMem_empty _)
    exact (congrArg₂ (· * ·) (flag_yes h₁) (flag_yes h₂)).trans (one_mul _)
  rfl

theorem Selected.force (h : P.Selected R T r s) {i : Fin m} (hi : i ∈ R.mandatory T) :
    R.take r i = P.one.other P.two := by
  by_cases he : R.tag = T.tag
  · simp only [Seats.mandatory,he,↓reduceIte,mem_singleton] at hi
    rw [hi,h.one,h.two,Relay.other,ite_eq_left (show (R.relay r).tag = (T.relay s).tag from he),
      R.last_take]
  simp [Seats.mandatory,he] at hi

theorem Selected.left (h : P.Selected R T r s) (hu : P.Spliced S y z x)
    (hc : CloseRows R T r s S E) (hs : ∀ i, 1 ≤ v * j.supply (R.pool i) y) :
    j.Discount v R (R.mandatory T) (Seats.enlarged (R.hits T r s)) E
      (fun _ ↦ P.one.other P.two) y x r := by
  have ho := hu.outside₁
  have hk := hu.kept₁
  rw [h.labels] at ho
  rw [h.one] at hk
  refine ⟨hs,two_changes h.aligned hc ho hk,fun _ ↦ h.force,?_⟩
  intro i hi hn
  have hx := hu.back
  rw [h.labels,h.one,h.two] at hx
  exact hx _ (mem_union_left _ (R.contains r i)) fun ha ↦
    (h.aligned.accounted ha).elim hi hn

theorem Selected.right (h : P.Selected R T r s) (hu : P.Spliced S y z x)
    (hc : CloseRows T R s r S F) (hs : ∀ i, 1 ≤ v * j.supply (T.pool i) z) :
    j.Discount v T (R.hits T r s) ∅ F (R.take r) z x s := by
  have ho := hu.outside₂
  have hk := hu.kept₂
  rw [h.labels,union_comm] at ho
  rw [h.two] at hk
  refine ⟨hs,two_changes h.aligned.symm hc ho hk,fun i hi ↦ (Seats.mem_hits.mp hi).symm,?_⟩
  intro i hi _
  have hx := hu.back
  rw [h.labels,h.one,h.two] at hx
  refine hx _ (mem_union_right _ (T.contains s i)) fun ha ↦ hi ?_
  have ha' := (((R.relay r).affected_iff _ _).mp ha).1
  exact Seats.mem_hits.mpr (h.aligned.symm.unique (T.belongs s i) ha')

end Pairing
end PathGrid

end CoulombBEC
