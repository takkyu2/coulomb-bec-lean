module

public import CoulombBEC.TrackSteps

/-!
# Both half intervals in a common increasing order of elapsed steps
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {n : ℕ} {A : Type} [AddCommGroup A]

def fromStart (i : Fin n) : TimeRange (n+1) := ⟨0,i.castSucc.succ,Fin.zero_le _⟩

def fromEnd (i : Fin n) : TimeRange (n+1) :=
  ⟨i.rev.castSucc.succ,Fin.last (n+1),Fin.le_last _⟩

def intervalOf (d : Bool) (i : Fin n) :=
  if d then fromEnd i else fromStart i

def sectionOf (d : Bool) (i : Fin n) := (intervalOf d i).block
def timeOf (d : Bool) (i : Fin n) := if d then i.rev else i
def halfTimes (n : ℕ) := univ.filter fun i : Fin n ↦ 2*(i.val+1) ≤ n+1

theorem section_card (d : Bool) (i : Fin n) : (sectionOf d i).card = i.val+1 := by
  have hh := (intervalOf d i).count
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  suffices ((sectionOf d i).card:ℝ) = ((i.val+1:ℕ):ℝ) by exact_mod_cast this
  refine hh.trans ?_
  cases d
  · simp [intervalOf,fromStart]
  · change ((n+1:ℕ):ℝ) - ((i.rev.val+1:ℕ):ℝ) = _
    rw [sub_eq_iff_eq_add,← Nat.cast_add]
    congr 1
    simp only [Fin.val_rev]
    omega

theorem section_nested (d : Bool) : StrictMono (sectionOf (n:=n) d) := by
  intro i j hij
  have he : sectionOf d i ⊆ sectionOf d j := by
    intro k hk
    cases d <;> simp only [sectionOf,intervalOf,fromStart,fromEnd,TimeRange.block,mem_filter,mem_univ,true_and,
      TimeRange.active,Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,
      Fin.val_rev,Bool.false_eq_true,ite_false,ite_true] at hk ⊢ <;> omega
  exact lt_of_le_of_ne he (by
    intro h
    have hh := congrArg Finset.card h
    rw [section_card,section_card] at hh
    omega)

theorem half_union (d : Bool) :
    ∃ r : Finset (Fin (n+1)), 2*r.card ≤ n+1 ∧ ∀ i ∈ halfTimes n, sectionOf d i ⊆ r := by
  by_cases h : (halfTimes n).Nonempty
  · let k := (halfTimes n).max' h
    exact ⟨sectionOf d k,by
      rw [section_card]
      exact (mem_filter.mp (max'_mem _ h)).2,fun i hi ↦
        (section_nested d).monotone (le_max' _ _ hi)⟩
  exact ⟨∅,by simp,fun _ hi ↦ (h ⟨_,hi⟩).elim⟩

theorem half_covers (i : Fin n) : i ∈ halfTimes n ∨ i.rev ∈ halfTimes n := by
  simp only [halfTimes,mem_filter,mem_univ,true_and,Fin.val_rev]
  omega

def orientedAt (d : Bool) (y a : A) := if d then -a else a-y

theorem orient_end (d : Bool) (v : Fin (n+1) → A) (i : Fin n) {y : A}
    (h : y = -originTrack v 0) :
    orientedAt d y (∑ k ∈ sectionOf d i, trackSteps v k) =
      originTrack v (timeOf d i).castSucc.succ := by
  rw [sectionOf,TimeRange.step_sum]
  have hh : originTrack v (Fin.last (n+1)) = 0 := by simp [originTrack]
  cases d <;> simp [orientedAt,timeOf,intervalOf,fromStart,fromEnd,h,hh]

end CoulombBEC
