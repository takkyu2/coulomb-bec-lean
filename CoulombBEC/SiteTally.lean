module

public import CoulombBEC.CoincidenceBand

/-!
# Pay a nonnegative site observable once per level and at the two endpoints
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

theorem tally_update {α β : Type} [DecidableEq α] (s : Finset α) (F : β → ℝ)
    (hn : ∀ z, 0 ≤ F z) (u : α → β) (a : α) (z : β) :
    (∑ i ∈ s, F (Function.update u a z i)) ≤ (∑ i ∈ s, F (u i)) + F z := by
  have he (i) (_ : i ∈ s) :
      F (Function.update u a z i) ≤ F (u i) + flag (i = a) * F z := by
    by_cases hi : i = a
    · rw [hi,Function.update_self,flag,ite_eq_left rfl,one_mul]
      exact le_add_of_nonneg_left (hn _)
    rw [Function.update_of_ne hi,flag,ite_eq_right hi,zero_mul,add_zero]
  have hu := sum_le_sum he
  rw [sum_add_distrib] at hu
  refine hu.trans (add_le_add_right ?_ _)
  exact lone_mark a (p:=fun i ↦ i = a) (fun _ _ hi ↦ hi) (hn _)
    (fun _ _ hi ↦ by rw [flag,ite_eq_left hi,one_mul])
    (fun _ _ hi ↦ by rw [flag,ite_eq_right hi,zero_mul])

namespace Curve

variable {b : Box} {D : ℝ} {m : ℕ} (P Q : Curve b D m)
    {F : Site → ℝ} (hn : ∀ z, 0 ≤ F z) (A : Finset (Fin m))

def tally (F : Site → ℝ) (A : Finset (Fin m)) :=
  F (P.loc 0) + F (P.loc (m+1)) + ∑ i ∈ A, F (P.loc (i.val+1))

def both (F : Site → ℝ) (A : Finset (Fin m)) := P.tally F A + Q.tally F A

include hn

theorem ends : F (P.loc 0) + F (P.loc (m+1)) ≤ P.tally F A :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ hn _)

theorem tally_nn : 0 ≤ P.tally F A := (add_nonneg (hn _) (hn _)).trans (P.ends hn A)
theorem both_nn : 0 ≤ P.both Q F A := add_nonneg (P.tally_nn hn A) (Q.tally_nn hn A)

theorem both_mono {B : Finset (Fin m)} (h : A ⊆ B) : P.both Q F A ≤ P.both Q F B := by
  have he (U : Curve b D m) : U.tally F A ≤ U.tally F B :=
    add_le_add_right (sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ hn _) _
  exact add_le_add (he P) (he Q)

end Curve

namespace Seats

variable {α : Type} [DecidableEq α] {m : ℕ} [NeZero m]
  {R : Seats α m} {r : R.Pick} {l : α → ℕ}

theorem Ranked.tally {b : Box} {D : ℝ} (h : R.Ranked r l) (P : Curve b D m)
    {F : Site → ℝ} (hn : ∀ z, 0 ≤ F z) {s : Finset α} (hs : s ⊆ (R.relay r).labels)
    {A : Finset (Fin m)} (ha : ∀ i ∈ s, l i = m+1 ∨ ∃ k ∈ A, l i = k.val+1) :
    (∑ i ∈ s, F (P.loc (l i))) ≤ P.tally F A := by
  have he (i : α) (hi : i ∈ s) : i ∈ insert R.tag (A.image (R.take r)) := by
    rcases cases_label (hs hi) with h'|⟨k,rfl⟩
    · exact mem_insert.mpr (.inl h')
    have hh := ha _ hi
    rw [h.chosen] at hh
    rcases hh with he|⟨v,hv,e⟩
    · omega
    have : k = v := Fin.ext (by omega)
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨v,hv,by rw [this]⟩))
  have ht : R.tag ∉ A.image (R.take r) := by
    intro he
    obtain ⟨v,_,hv⟩ := mem_image.mp he
    exact R.other r v hv
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun i ↦ F (P.loc (l i))) (fun _ hi ↦ he _ hi)
    (fun _ _ _ ↦ hn _)).trans ?_
  rw [sum_insert ht,sum_image (R.take_inj r).injOn,h.tag,Curve.tally]
  simp only [h.chosen]
  linarith only [hn (P.loc 0)]

end Seats

end CoulombBEC
