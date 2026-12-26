module

public import CoulombBEC.QuietLevels

/-!
# Only the two chosen labels can differ at a tested interior cell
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

variable {u z : j.Tracks}
  (hu : (C.duo D d f h k).Spliced (C.closeSet D d f h k) x y u)

theorem occupant {r : (C.seats d).Pick} (L : Lane n m) (i : Fin m) (a : ℕ)
    {v : Fin b.N} (hv : v ∈ j.binAt Y g.radius (meshSite (L.lifted (i.val+1) a)))
    (hc : v ∈ ((C.seats d).relay r).labels) :
    v = (C.seats d).take r i ∧
      L.lifted (i.val+1) a = C.lane.lifted (i.val+1) (d.level i.val) := by
  have hh : i.val+1 ≤ n/2 := (show i.val+1 ≤ m+1 by omega).trans L.size
  rcases Seats.cases_label hc with rfl|⟨v,rfl⟩
  · have he := C.grid.same hv C.finish
    have hx := Lane.cast_distinct hh C.lane.size (congrFun he 0)
    omega
  have he := C.grid.same hv ((C.seats d).belongs r v)
  have hx := Lane.cast_distinct hh
    ((show v.val+1 ≤ m+1 by omega).trans C.lane.size) (congrFun he 0)
  have hv' : v = i := Fin.ext (by omega)
  subst v
  refine ⟨rfl,?_⟩
  change L.lifted (i.val+1) a = d.inner C.lane i at he
  rwa [Detour.inner,Detour.cell,d.rise_at i.val i.isLt] at he

include hu in
theorem few : (C.corridor D).screen.Few g j Y u (sides x y) := by
  intro b p hp
  let i : Fin m := ⟨p.1.val,hp.1⟩
  let L := sides C.lane D.lane b
  refine ⟨{(C.seats d).take r i,(D.seats f).take s i},?_,?_⟩
  · exact le_trans (card_insert_le ..) (by simp)
  intro v hv hn
  have he : v ∉ (C.duo D d f h k).labels := by
    intro he
    rcases mem_union.mp he with he|he
    · exact hn (mem_insert.mpr (.inl (C.occupant d L i p.2 hv he).1))
    exact hn (mem_insert.mpr (.inr (mem_singleton.mpr (D.occupant f L i p.2 hv he).1)))
  cases b
  · exact hu.outside₁ v he
  exact hu.outside₂ v he

end PathGrid.Crossing

end CoulombBEC
