module

public import CoulombBEC.RelayLevels

/-!
# The sites assigned to a selected label, including the common-tag correction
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

def route := d.curve C.grid C.lane

omit [NeZero m] in
theorem start_eq : (C.route d).loc 0 = meshSite C.lane.entry := by
  change meshSite (d.cell C.lane 0) = _
  rw [Detour.cell_entry]

omit [NeZero m] in
theorem finish_eq : (C.route d).loc (m+1) = meshSite C.lane.exitCell := by
  change meshSite (d.cell C.lane (m+1)) = _
  rw [Detour.cell_exit]

variable {r : (C.seats d).Pick} (h : (C.seats d).Ranked r l)

include h in
theorem positioned (a) (ha : a ∈ ((C.seats d).relay r).labels) :
    spatial b (j.location Y a) ((C.route d).loc (l a)) ≤ g.radius := by
  rcases Seats.cases_label ha with rfl|⟨i,rfl⟩
  · rw [h.tag,C.finish_eq]
    exact in_bin.mp C.finish
  rw [h.chosen]
  exact C.pick d r i

theorem labeled {r : (C.seats d).Pick} (h : (C.seats d).Ranked r l) :
    j.LabeledRow (C.route d) ((C.seats d).relay r) Y C.dest l := by
  have hu : g.radius ≤ g.tube := by unfold Gate.tube Gate.pitch; linarith only [g.radius_pos]
  refine ⟨h.inject,fun i hi ↦ (h.bounds i hi).1,fun i hi ↦ (h.bounds i hi).2,h.tag,?_,?_⟩
  · intro i hi
    rw [spatial.flip]
    exact (C.positioned d h i hi).trans hu
  rw [C.start_eq,spatial.flip]
  exact C.start.trans hu

def berth (r : (C.seats d).Pick) (l : Fin b.N → ℕ) (a : Fin b.N) :=
  if a = ((C.seats d).relay r).last then meshSite C.lane.exitCell else (C.route d).loc (l a)

include h in
theorem berth_tag :
    C.berth d r l ((C.seats d).relay r).tag = meshSite C.lane.exitCell := by
  rw [berth,ite_eq_right (Ne.symm (Relay.last_ne _))]
  change (C.route d).loc (l (C.seats d).tag) = _
  rw [h.tag,C.finish_eq]

include h in
theorem cover (a) (ha : a ∈ ((C.seats d).relay r).labels) :
    j.Covers (Y a) (C.berth d r l a) g.tube g.tube := by
  rw [berth]
  split <;> rename_i he
  · subst a
    let A := (C.seats d).relay r
    have hv := C.adj d r A.last A.last_mem
    rw [A.next_last,Function.update_of_ne A.last_ne] at hv
    have hh : spatial b (meshSite (Y A.last)) (meshSite (Y C.tag)) ≤
        g.tube/128-1/128 := hv.flip.spatial
    have hf : spatial b (meshSite (Y C.tag)) (meshSite C.lane.exitCell) ≤ g.radius :=
      in_bin.mp C.finish
    change spatial b (meshSite (Y A.last)) (meshSite C.lane.exitCell) + g.tube/8 ≤ g.tube
    have hu := (spatial.tri b _ _ _).trans (add_le_add hh hf)
    unfold Gate.tube Gate.pitch at *
    linarith only [hu,g.radius_pos]
  exact Gate.covers (C.positioned d h a ha)

include h in
theorem eligible (hx : C.lane.chosen g j Y d x)
    (a) (ha : a ∈ ((C.seats d).relay r).labels) :
    g.Eligible j Y (C.berth d r l a) := by
  rw [berth]
  split
  · exact hx.1.finish
  rcases Seats.cases_label ha with rfl|⟨i,rfl⟩
  · rw [h.tag,C.finish_eq]
    exact hx.1.finish
  rw [h.chosen]
  exact (hx.interior i).toEligible

end PathGrid.Crossing

end CoulombBEC
