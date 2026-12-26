module

public import CoulombBEC.ObservedPair

/-!
# The count denominators change only in the specified finite band
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def Gate.zone (g : Gate) := PathGrid.widthCut g.tube g.tube
def Gate.fringe (g : Gate) := PathGrid.widthNear g.tube g.tube

theorem Gate.zone_pos (g : Gate) : 0 < g.zone :=
  PathGrid.cut_pos g.tube_large (zero_lt_one.trans_le g.tube_large)

theorem Gate.zone_le (g : Gate) : g.zone ≤ g.fringe :=
  PathGrid.cut_near g.tube_large (zero_lt_one.trans_le g.tube_large)

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

def nearSet := (C.route d).band (D.route f) g.fringe

omit [NeZero m] in
theorem near_flip : C.nearSet D d f = D.nearSet C f d := Curve.band_flip ..

omit [NeZero m] in
theorem coincide {i : Fin m} {a : Fin b.N} (ha : a ∈ C.pool d i)
    (hb : a ∈ D.pool f i) : i ∈ C.nearSet D d f := by
  have he : d.inner C.lane i = f.inner D.lane i := C.grid.same ha hb
  apply (Curve.mem_band ..).mpr
  refine (Curve.sep_le ..).trans ?_
  change spatial b (meshSite (d.inner C.lane i)) (meshSite (f.inner D.lane i)) ≤ _
  rw [he,spatial.self]
  exact g.zone_pos.le.trans g.zone_le

omit [NeZero m] in
theorem hits (r : (C.seats d).Pick) (s : (D.seats f).Pick) :
    (C.seats d).hits (D.seats f) r s ⊆ C.nearSet D d f := by
  intro i hi
  exact C.coincide D d f ((C.seats d).belongs r i)
    ((Seats.mem_hits.mp hi).symm ▸ (D.seats f).belongs s i)

def closeSet {r : (C.seats d).Pick} {s : (D.seats f).Pick}
    (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l) :=
  (C.duo D d f h k).strip (C.route d) (D.route f) l g.zone

theorem close_left :
    CloseRows (C.seats d) (D.seats f) r s (C.closeSet D d f h k) (C.nearSet D d f) := by
  intro i hi
  refine ⟨?_,fun he ↦ hi (C.coincide D d f he ((D.seats f).belongs s i))⟩
  intro he
  have hh := (Pairing.mem_strip.mp he).2
  rw [h.chosen] at hh
  exact hi ((Curve.mem_band ..).mpr (hh.trans g.zone_le))

theorem close_right :
    CloseRows (D.seats f) (C.seats d) s r (C.closeSet D d f h k) (C.nearSet D d f) := by
  intro i hi
  refine ⟨?_,fun he ↦ hi (C.coincide D d f ((C.seats d).belongs r i) he)⟩
  intro he
  have hh := (Pairing.mem_strip.mp he).2
  rw [k.chosen] at hh
  exact hi ((Curve.mem_band ..).mpr (hh.trans g.zone_le))

end PathGrid.Crossing

end CoulombBEC
