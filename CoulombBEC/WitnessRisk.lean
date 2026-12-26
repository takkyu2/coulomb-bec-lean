module

public import CoulombBEC.DetourRecords
public import CoulombBEC.DispatchComparison

/-!
# The probability of a packed family of excursions decays at rate proportional to density
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof

variable {n : ℕ} {U : Finset (Node n)} {b : Box} {τ e c : ℝ} {j : PathGrid b τ}

abbrev Choice (U : Finset (Node n)) := ↥(U.pi Selections)

def checkAt (x : Choice U) (p : Node n) :=
  if h : p ∈ U then x.val p h else (false,∅)

theorem checkAt_mem (x : Choice U) {p : Node n} (hp : p ∈ U) :
    checkAt x p ∈ Selections p := by
  rw [checkAt,dite_eq_left hp]
  exact mem_pi.mp x.property _ hp

theorem weight_pos (hn : U.Nonempty) (hu : ∀ x ∈ U, 0 < x.2) : 0 < weight U :=
  sum_pos hu hn

namespace Pair

variable {A : Pair n j.Path}

def Rare (A : Pair n j.Path) (e c : ℝ) :=
  ∀ S : Finset (Point n), S.Nonempty → (S : Set (Point n)).Pairwise Apart →
    j.chance e (fun a ↦ ∀ x ∈ S, A.alarm a x.1 x.2) ≤ exp (-(c*S.card))

theorem Rare.trace (h : A.Rare e c) (hv : j.Valid e) (hτ : 0 < τ)
    (hd : Packed U) (hn : U.Nonempty) (hu : ∀ x ∈ U, 0 < x.2) :
    j.chance e (A.noted U) ≤ exp ((5-c)*weight U) := by
  let S (x : Choice U) := U.biUnion (sample ∘ checkAt x)
  let G := fun (x : Choice U) (a : j.Path) ↦ ∀ p ∈ S x, A.alarm a p.1 p.2
  have he (x : Choice U) : j.chance e (G x) ≤ exp (-(c*weight U)) := by
    obtain ⟨hp,hc⟩ := sample_separated (w:=checkAt x) hd hu (fun _ ↦ checkAt_mem x)
    have hs : (S x).Nonempty := card_pos.mp (hc.symm ▸ weight_pos hn hu)
    exact (h (S x) hs hp).trans_eq (by rw [show (S x).card = weight U from hc])
  have hb (a : j.Path) (ha : A.noted U a) : ∃ x, G x a := by
    choose f hf hg using (fun p hp ↦ (ha p hp).2)
    let x : Choice U := ⟨f,mem_pi.mpr hf⟩
    refine ⟨x,fun p hp ↦ ?_⟩
    obtain ⟨i,hi,hp'⟩ := mem_biUnion.mp hp
    have hh : checkAt x i = f i hi := by rw [checkAt,dite_eq_left hi]
    exact hg i hi p (by rwa [Function.comp_apply,hh] at hp')
  refine (hv.union hτ _ G hb).trans ((sum_le_sum (fun x _ ↦ he x)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hm : (Fintype.card (Choice U) : ℝ) ≤ exp (5*weight U) := by
    unfold Choice
    rw [Fintype.card_coe,card_pi,Nat.cast_prod]
    exact choice_weight hu
  exact (mul_le_mul_of_nonneg_right hm (exp_pos _).le).trans_eq (by
    rw [← exp_add,sub_mul,sub_eq_add_neg])

end Pair
end Roof

end CoulombBEC
