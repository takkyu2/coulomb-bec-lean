module

public import CoulombBEC.SiteTally

/-!
# A single payment at the exit absorbs the exceptional predecessor of the first tag
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

theorem center_tally {F : Site → ℝ} (hn : ∀ z, 0 ≤ F z)
    {U : Finset (Fin b.N)} (hu : U ⊆ (C.duo D d f h k).labels)
    {A : Finset (Fin m)} (ha : ∀ i ∈ U, l i = m+1 ∨ ∃ v ∈ A, l i = v.val+1) :
    (∑ i ∈ U, F ((C.duo D d f h k).center i)) ≤
      (C.route d).both (D.route f) F A + F ((C.route d).loc (m+1)) := by
  let I := ((C.seats d).relay r).labels
  let J := ((D.seats f).relay s).labels
  have hs : U \ I ⊆ J := fun i hi ↦
    (mem_union.mp (hu (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have hp := h.tally (C.route d) hn (s:=U ∩ I) inter_subset_right (A:=A)
    (fun _ hi ↦ ha _ (mem_inter.mp hi).1)
  have hq := k.tally (D.route f) hn hs (A:=A) (fun _ hi ↦ ha _ (mem_sdiff.mp hi).1)
  have he : (∑ i ∈ U ∩ I, F ((C.duo D d f h k).center i)) ≤
      (C.route d).tally F A + F ((C.route d).loc (m+1)) := by
    rw [C.finish_eq]
    refine le_trans ?_ ((tally_update (U ∩ I) F hn (fun i ↦ (C.route d).loc (l i))
      ((C.seats d).relay r).last (meshSite C.lane.exitCell)).trans (add_le_add_left hp _))
    refine sum_le_sum fun i hi ↦ le_of_eq ?_
    have hc : (C.duo D d f h k).center i = C.berth d r l i :=
      ite_eq_left (mem_inter.mp hi).2
    rw [hc,berth]
    split <;> rename_i hh
    · rw [hh,Function.update_self]
    rw [Function.update_of_ne hh]
  have hg : (∑ i ∈ U \ I, F ((C.duo D d f h k).center i)) ≤ (D.route f).tally F A := by
    refine le_trans ?_ hq
    exact sum_le_sum fun i hi ↦ (congrArg F (show (C.duo D d f h k).center i =
      (D.route f).loc (l i) from ite_eq_right (mem_sdiff.mp hi).2)).le
  rw [← sum_inter_add_sum_sdiff U I,Curve.both]
  linarith only [he,hg]

end PathGrid.Crossing

end CoulombBEC
