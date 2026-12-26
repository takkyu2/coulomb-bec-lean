module

public import CoulombBEC.RecoveryCode

/-!
# Away from the finitely many recorded levels, all paid sites are at height zero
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

def mask (m : ℕ) (U : Finset (Node n)) : Finset (Fin m) :=
  univ.filter fun i : Fin m ↦ (i.val:ZMod n) ∈ Roof.surround U

omit [NeZero n] in
theorem mem_mask {i : Fin m} : i ∈ mask m U ↔ (i.val:ZMod n) ∈ Roof.surround U := by
  simp only [mask,mem_filter,mem_univ,true_and]

include C in
theorem mask_size (hu : ∀ x ∈ U, 0 < x.2) : (mask m U).card ≤ 5*Roof.weight U := by
  refine le_trans ?_ (surround_size hu)
  refine card_le_card_of_injOn (fun i : Fin m ↦ (i.val:ZMod n))
    (fun _ hi ↦ mem_mask.mp hi) ?_
  intro i _ k _ he
  exact Fin.ext ((C.val_slot i).symm.trans ((congrArg ZMod.val he).trans (C.val_slot k)))

variable {C}

theorem Recorded.unmarked (h : C.Recorded p U) {i : Fin m} (hi : i ∉ mask m U) :
    ¬ C.exceptional p i.val := by
  intro he
  exact hi (mem_mask.mpr ((C.watch j).covers_halo h.2 he he.1 (near_self _ _)))

theorem same_cost {s : Rides n m} (i : Fin m)
    (he : ∀ w, levels r w i.val = levels s w i.val) :
    (C.left r.1).loc (i.val+1) = (C.left s.1).loc (i.val+1) ∧
    (C.right r.2).loc (i.val+1) = (C.right s.2).loc (i.val+1) := by
  have ha : r.1.level i.val = s.1.level i.val := he false
  have hb : r.2.level i.val = s.2.level i.val := he true
  simp only [left,right,Detour.curve,Detour.cell,Detour.rise_at _ i.val i.isLt,ha,hb,and_self]

theorem same_sep {s : Rides n m} (i : Fin m)
    (he : ∀ w, levels r w i.val = levels s w i.val) :
    C.sep r (i.val+1) = C.sep s (i.val+1) := by
  obtain ⟨ha,hb⟩ := same_cost (C:=C) (r:=r) (s:=s) i he
  rw [sep,sep,Curve.sep,Curve.sep,C.end_fixed r,C.end_fixed s,
    Curve.gap,Curve.gap,ha,hb]

omit [NeZero n] in
theorem marked_match {s : Rides n m} (hz : (encoder n m).sign U r = (encoder n m).sign U s)
    {i : Fin m} (hi : i ∈ mask m U) : ∀ w, levels r w i.val = levels s w i.val := by
  intro w
  simpa only [encoder_top] using (encoder n m).sign_eq hz (mem_mask.mp hi) w

theorem Recorded.paid (h : C.Recorded p U) (hr : C.Below r p)
    {i : Fin m} (hi : i ∉ mask m U) (hh : C.sep r (i.val+1) ≤ g.fringe + 2*g.tube) :
    ∀ w, levels r w i.val = levels C.still w i.val := by
  obtain ⟨ha,hb⟩ := C.rest hr (h.unmarked hi) hh
  intro w
  cases w
  · exact ha
  exact hb

def zone (C : Corridor g b n m) (U : Finset (Node n)) := C.band C.still ∪ mask m U

theorem Recorded.band (h : C.Recorded p U) (hr : C.Below r p) :
    C.band r ⊆ C.zone U := by
  intro i hi
  by_cases he : i ∈ mask m U
  · exact mem_union_right _ he
  refine mem_union_left _ ((Curve.mem_band ..).mpr ?_)
  have hh : C.sep r (i.val+1) ≤ g.fringe := (Curve.mem_band ..).mp hi
  have heq := same_sep (C:=C) (r:=r) (s:=C.still) i (h.paid hr he
    (le_add_of_le_of_nonneg hh (by have := g.tube_large; positivity)))
  exact heq.ge.trans hh

end Corridor

end CoulombBEC
