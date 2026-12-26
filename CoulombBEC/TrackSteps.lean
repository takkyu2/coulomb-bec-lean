module

public import CoulombBEC.FreeTrack
public import CoulombBEC.DyadicInterval

/-!
# Independent increments and selected time intervals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [AddCommGroup A] {T D : ℕ}

def trackSteps (x : Fin T → A) (i : Fin T) :=
  originTrack x i.succ - originTrack x i.castSucc

def TimeRange.block (I : TimeRange T) := univ.filter I.active

theorem TimeRange.step_clip (I : TimeRange T) (i : Fin T) (g : Fin (T+1) → A) :
    g (I.clip i.succ) - g (I.clip i.castSucc) =
      if I.active i then g i.succ - g i.castSucc else 0 := by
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

theorem steps_total (g : Fin (T+1) → A) :
    (∑ i : Fin T, (g i.succ - g i.castSucc)) = g (Fin.last T) - g 0 := by
  have hh := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
  rw [sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm,hh,add_comm])

theorem TimeRange.step_sum (I : TimeRange T) (x : Fin T → A) :
    (∑ i ∈ I.block, trackSteps x i) = originTrack x I.r - originTrack x I.l := by
  have he := steps_total (fun j ↦ originTrack x (I.clip j))
  simp only [I.step_clip,I.clip_left,I.clip_right] at he
  rw [block,sum_filter]
  exact he

theorem steps_finish (x : Fin T → A) : (∑ i, trackSteps x i) = -originTrack x 0 := by
  rw [show (∑ i, trackSteps x i) = _ from steps_total (originTrack x)]
  simp [originTrack]

theorem trackSteps_injective : Function.Injective (trackSteps (T:=T) (A:=A)) := by
  intro x y h
  funext t
  let I : TimeRange T := ⟨t.castSucc,Fin.last T,Fin.le_last _⟩
  have hh := I.step_sum x
  rw [h,I.step_sum] at hh
  simpa [I,originTrack] using hh.symm

def stepsEquiv [Fintype A] : Equiv.Perm (Fin T → A) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp trackSteps_injective)

theorem ClockBlock.card (e : ClockBlock D) (h : T = 2^D) :
    (e.time h).block.card = e.steps := by
  have hw := (e.time h).count
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hw
  suffices ((e.time h).block.card:ℝ) = e.steps by exact_mod_cast this
  refine hw.trans ?_
  change (((e.2.val+1)*e.steps:ℕ):ℝ) - ((e.2.val*e.steps:ℕ):ℝ) = _
  push_cast
  ring

end CoulombBEC
