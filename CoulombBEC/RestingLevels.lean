module

public import CoulombBEC.CostFromCode

/-!
# Two fixed sets of sites suffice for near contacts and their predecessors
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

def sampled (r : Rides n m) (F : Site → ℝ) (i : ℕ) :=
  F ((C.left r.1).loc i) + F ((C.right r.2).loc i)

def tally (r : Rides n m) (F : Site → ℝ) (A : Finset (Fin m)) :=
  (C.left r.1).both (C.right r.2) F A

theorem sampled_nn (r : Rides n m) {F : Site → ℝ} (hn : ∀ z, 0 ≤ F z) (i : ℕ) :
    0 ≤ C.sampled r F i := add_nonneg (hn _) (hn _)

theorem tally_eq (r : Rides n m) (F : Site → ℝ) (A : Finset (Fin m)) :
    C.tally r F A = C.sampled r F 0 + C.sampled r F (m+1) +
      ∑ v ∈ A, C.sampled r F (v.val+1) := by
  unfold tally Curve.both Curve.tally sampled
  rw [sum_add_distrib]
  ring

theorem endpoints (r : Rides n m) (F : Site → ℝ) (i : ℕ) (hi : i = 0 ∨ i = m+1) :
    C.sampled r F i = C.sampled C.still F i := by
  rcases hi with rfl|rfl <;>
    simp only [sampled,left,right,Detour.curve,Detour.cell_entry,Detour.cell_exit]

def Printed (r : Rides n m) (A : Finset (Fin m)) (U : Finset (Node n)) :=
  ∀ i ∈ A, i ∉ mask m U → ∀ w, levels r w i.val = levels C.still w i.val

variable {C}

theorem Recorded.printed (h : C.Recorded p U) (hr : C.Below r p) :
    C.Printed r (C.band r) U := by
  intro i hi hn
  have he : C.sep r (i.val+1) ≤ g.fringe := (Curve.mem_band ..).mp hi
  exact h.paid hr hn (le_add_of_le_of_nonneg he (by have := g.tube_large; positivity))

theorem Recorded.affected [NeZero m] (h : C.Recorded p U) (hr : C.Below r p)
    {H : Finset (Fin m)} (hh : H ⊆ C.band r) :
    C.Printed r (insert (Seats.finalSlot m) (Seats.enlarged H)) U := by
  intro i hi hn
  rcases mem_insert.mp hi with he|hi
  · subst i
    intro w
    cases w
    · exact r.1.last
    exact r.2.last
  rcases mem_union.mp hi with hi|hi
  · exact h.printed hr i (hh hi) hn
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  exact h.paid hr hn ((C.next_sep r k).trans
    (add_le_add_left ((Curve.mem_band ..).mp (hh hk)) _))

end Corridor

end CoulombBEC
