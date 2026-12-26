module

public import CoulombBEC.PhysicalRow

/-!
# Two actual relay choices produce a common center map and the required label permutations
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

def duo {r : (C.seats d).Pick} {s : (D.seats f).Pick}
    (h : (C.seats d).Ranked r l) (_k : (D.seats f).Ranked s l) : j.Pairing where
  one := (C.seats d).relay r
  two := (D.seats f).relay s
  old := Y
  base := Y
  center := fun i ↦ if i ∈ ((C.seats d).relay r).labels then C.berth d r l i
    else (D.route f).loc (l i)
  a := C.dest
  c := D.dest
  z := meshSite C.lane.entry
  w := meshSite D.lane.entry
  wide := g.tube
  large := g.tube_large
  last := by
    intro _
    rw [ite_eq_left (Relay.last_mem _),ite_eq_left (Relay.member _),C.berth_tag d h]
    exact ite_eq_left rfl

theorem selected :
    (C.duo D d f h k).Selected (C.seats d) (D.seats f) r s :=
  ⟨C.aligned D d f,rfl,rfl⟩

theorem steps : (C.duo D d f h k).Steps :=
  ⟨C.adj d r,D.adj f s,fun he ↦ ((C.aligned D d f).symm.tag he).symm⟩

theorem routed :
    (C.duo D d f h k).Routed (C.route d) (D.route f) l :=
  ⟨Detour.together C.grid C.lane D.lane d f,C.labeled d h,D.labeled f k,h.advance⟩

theorem centered (i : Fin b.N) (hi : i ∈ (C.duo D d f h k).labels) :
    (i ∈ ((C.seats d).relay r).labels ∧ (C.duo D d f h k).center i = C.berth d r l i) ∨
    (i ∈ ((D.seats f).relay s).labels ∧
      (C.duo D d f h k).center i = (D.route f).loc (l i)) := by
  by_cases hc : i ∈ ((C.seats d).relay r).labels
  · exact .inl ⟨hc,ite_eq_left hc⟩
  exact .inr ⟨(mem_union.mp hi).resolve_left hc,ite_eq_right hc⟩

theorem local_pair : (C.duo D d f h k).Local g.tube := by
  refine ⟨?_,Gate.covers C.start,Gate.covers D.start⟩
  intro i hi
  rcases C.centered D d f h k i hi with ⟨hc,he⟩|⟨hc,he⟩
  · rw [he]
    exact C.cover d h i hc
  rw [he]
  exact Gate.covers (D.positioned f k i hc)

end PathGrid.Crossing

end CoulombBEC
