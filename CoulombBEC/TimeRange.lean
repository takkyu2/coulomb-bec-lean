module

public import CoulombBEC.PathTwist

/-!
# Time intervals and telescoping identities on a finite path
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {T : ℕ}

structure TimeRange (T : ℕ) where
  l : Fin (T+1)
  r : Fin (T+1)
  ordered : l ≤ r

namespace TimeRange

def active (I : TimeRange T) (i : Fin T) : Prop := I.l.val ≤ i.val ∧ i.val < I.r.val
instance (I : TimeRange T) (i : Fin T) : Decidable (I.active i) :=
  inferInstanceAs (Decidable (I.l.val ≤ i.val ∧ i.val < I.r.val))

def clip (I : TimeRange T) (j : Fin (T+1)) :=
  if j.val ≤ I.l.val then I.l else if I.r.val ≤ j.val then I.r else j

theorem clip_left (I : TimeRange T) : I.clip 0 = I.l := by simp [clip]

theorem clip_right (I : TimeRange T) : I.clip (Fin.last T) = I.r := by
  have := I.ordered
  unfold clip
  simp only [Fin.val_last]
  split_ifs <;> omega

theorem clip_step (I : TimeRange T) (i : Fin T) (f : Fin (T+1) → ℝ) :
    f (I.clip i.succ) - f (I.clip i.castSucc) =
      if I.active i then f i.succ - f i.castSucc else 0 := by
  have ho := I.ordered
  have hs : i.succ.val = i.val + 1 := rfl
  have hc : i.castSucc.val = i.val := rfl
  unfold clip
  by_cases hx : I.active i
  · rw [ite_eq_left hx]
    unfold active at hx
    congr 2 <;> split_ifs <;> omega
  rw [ite_eq_right hx]
  unfold active at hx
  apply sub_eq_zero.mpr
  congr 1
  split_ifs <;> omega

theorem full_sum (f : Fin (T+1) → ℝ) :
    (∑ i : Fin T, (f i.succ - f i.castSucc)) = f (Fin.last T) - f 0 := by
  have hh := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [sum_sub_distrib]
  linarith only [hh]

theorem telescope (I : TimeRange T) (f : Fin (T+1) → ℝ) :
    (∑ i : Fin T, if I.active i then f i.succ - f i.castSucc else 0) = f I.r - f I.l := by
  have he := full_sum (fun j ↦ f (I.clip j))
  simp only [clip_step,clip_left,clip_right] at he
  exact he

theorem count (I : TimeRange T) :
    (∑ i : Fin T, if I.active i then (1:ℝ) else 0) = (I.r.val:ℝ) - I.l.val := by
  have he := I.telescope (fun j ↦ (j.val:ℝ))
  simpa only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one,add_sub_cancel_left] using he

end TimeRange

end CoulombBEC
