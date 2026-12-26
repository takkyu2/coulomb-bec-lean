module

public import CoulombBEC.RecordedLevels

/-!
# The cost of a displaced pair is bounded by the base cost and the recorded length
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

variable {C}

theorem Recorded.cost (h : C.Recorded p U) (hr : C.Below r p)
    (hu : ∀ x ∈ U, 0 < x.2) :
    C.cost r ≤ 4*C.reference + 5*Roof.weight U := by
  let S := (mask m U).image fun i ↦ i.val+1
  have hh (i : ℕ) (hi : i ∈ range (m+2)) :
      decay 2 (C.sep r i) ≤ 4*decay 2 (C.sep C.still i) + flag (i ∈ S) := by
    by_cases hm : i ∈ S
    · rw [flag,ite_eq_left hm]
      exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num)
        (decay.pos _ (C.sep_nn ..)).le) (decay.le_one _ (C.sep_nn ..))
    refine le_add_of_le_of_nonneg ?_ (flag_nn _)
    by_cases he : i = 0 ∨ i = m+1
    · rw [C.sep_fixed r i he]
      linarith only [decay.pos 2 (C.sep_nn C.still i)]
    have hi' := mem_range.mp hi
    let v : Fin m := ⟨i-1,by omega⟩
    have heq : i = v.val+1 := by dsimp [v]; omega
    have hv : v ∉ mask m U := fun e ↦ hm (mem_image.mpr ⟨v,e,heq.symm⟩)
    rw [heq]
    exact C.stable hr (h.unmarked hv)
  have he := sum_le_sum hh
  rw [sum_add_distrib,← mul_sum] at he
  have hq : (∑ i ∈ range (m+2), flag (i ∈ S)) ≤ 5*(Roof.weight U:ℝ) := by
    have hh : S.card ≤ 5*Roof.weight U := card_image_le.trans (C.mask_size hu)
    classical
    have hx : (∑ i ∈ range (m+2), flag (i ∈ S)) =
        (((range (m+2)).filter fun i ↦ i ∈ S).card:ℝ) := by
      have ht (i : ℕ) (_ : i ∈ range (m+2)) :
          flag (i ∈ S) = if i ∈ S then (1:ℝ) else 0 := by
        by_cases e : i ∈ S <;> simp [flag,e]
      rw [sum_congr rfl ht,sum_boole]
    rw [hx]
    exact_mod_cast (card_le_card (show (range (m+2)).filter (fun i ↦ i ∈ S) ⊆ S
      from fun _ hi ↦ (mem_filter.mp hi).2)).trans hh
  unfold reference Corridor.cost Curve.score
  rw [C.end_fixed r]
  unfold sep at he
  linarith only [he,hq,decay.pos 1 ((C.left C.still.1).endGap_nn (C.right C.still.2))]

theorem zone_size (C : Corridor g b n m) (hu : ∀ x ∈ U, 0 < x.2) :
    ((C.zone U).card:ℝ) ≤ (1+g.fringe)^2 * C.reference + 5*Roof.weight U := by
  refine (Nat.cast_le (α:=ℝ) |>.mpr (card_union_le ..)).trans ?_
  rw [Nat.cast_add]
  exact add_le_add (Curve.count_band ..) (by exact_mod_cast C.mask_size hu)

end Corridor

end CoulombBEC
