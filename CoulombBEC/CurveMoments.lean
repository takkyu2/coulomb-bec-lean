module

public import CoulombBEC.CellMoments

/-!
# Uniform field budget on a displaced row and at both of its ends
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {g : Gate} {n m : ℕ} [NeZero n] {τ : ℝ} {j : PathGrid b τ} {E : j.Tilt}
    {f : Amp b.N} {F : FieldFn b.N}

namespace Detour

def levelsPaid (A : Finset (Fin m)) :=
  insert 0 (insert (m+1) (A.image fun i ↦ i.val+1))

theorem paid_bound {A : Finset (Fin m)} {i : ℕ} (hi : i ∈ levelsPaid A) : i ≤ m+1 := by
  rw [levelsPaid,mem_insert,mem_insert,mem_image] at hi
  rcases hi with hi|hi|⟨v,_,hv⟩ <;> omega

theorem paid_size (A : Finset (Fin m)) : (levelsPaid A).card ≤ A.card+2 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ card_image_le)))

theorem tally_sum (P : Curve b τ m) (A : Finset (Fin m)) (H : Site → ℝ) :
    P.tally H A = ∑ i ∈ levelsPaid A, H (P.loc i) := by
  have he : m+1 ∉ A.image (fun i ↦ i.val+1) := by
    intro he
    obtain ⟨v,_,hv⟩ := mem_image.mp he
    omega
  have hi : Set.InjOn (fun i : Fin m ↦ i.val+1) ↑A :=
    fun _ _ _ _ e ↦ Fin.ext (Nat.add_right_cancel e)
  rw [levelsPaid,sum_insert (by simp),sum_insert he,sum_image hi,Curve.tally,add_assoc]

theorem row_moment (hg : g.Grid b n) (h : j.ProbedCells E g n)
    (L : Lane n m) (d : Detour n m) (A : Finset (Fin m)) :
    j.survey E (fun p ↦ exp (160 * (d.curve hg L).tally (j.loadAt g p) A)) ≤
      exp (g.momentCost τ * (A.card+2)) := by
  let S := (levelsPaid A).image (d.cell L)
  have hn : S.Nonempty := ⟨_,mem_image.mpr ⟨0,mem_insert_self ..,rfl⟩⟩
  have hi : Set.InjOn (fun a : Cell n ↦ a 0) ↑S := by
    intro a ha c hc he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
    exact congrArg _ (Lane.cast_distinct ((paid_bound hi).trans L.size)
      ((paid_bound hk).trans L.size) he)
  have hj : Set.InjOn (d.cell L) ↑(levelsPaid A) :=
    fun i hi k hk e ↦ index_eq (paid_bound hi) (paid_bound hk) e
  have hx := h S hn hi
  simp only [S,sum_image hj] at hx
  simp only [tally_sum]
  refine hx.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans (g.momentCost_ge τ))))
  exact_mod_cast (show S.card ≤ A.card+2 from card_image_le.trans (paid_size A))

end Detour

end CoulombBEC
