module

public import CoulombBEC.AdmissionThreshold

/-!
# The deterministic route selected by a terminal configuration and the short tracks
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Lane

variable {n m : ℕ} [NeZero n] {b : Box} {τ : ℝ} {j : PathGrid b τ}
    {g : Gate} {X Y : j.Point} {L : Lane n m} {y : j.Tracks} {d : Detour n m}

def block (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) (y : j.Tracks) :
    Roof.Field n := ((screen fun _ ↦ L).test g j Y).alarm (fun _ ↦ y) false

def height (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) (y : j.Tracks) :=
  Roof.level (L.block g j Y y) (n/2)

theorem capped : Roof.Capped (L.block g j Y y) (n/2) :=
  ((screen fun _ ↦ L).test g j Y).capped (fun _ ↦ y) false

theorem ramp (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) (y : j.Tracks) :
    Roof.Lipschitz (L.height g j Y y) := Roof.ramp capped

structure Ends (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) : Prop where
  start : g.Eligible j Y (meshSite L.entry)
  finish : g.Eligible j Y (meshSite L.exitCell)

def accepts (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) (y : j.Tracks) :=
  L.Ends g j Y ∧ Suitable m (L.height g j Y y)

def chosen (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) (d : Detour n m)
    (y : j.Tracks) := L.Ends g j Y ∧ d.level = L.height g j Y y

def gain (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) (d : Detour n m)
    (y : j.Tracks) := flag (L.chosen g j Y d y)

theorem chosen.interior (h : L.chosen g j Y d y) (i : Fin m) :
    g.OpenCell j Y (meshSite (d.cell L (i.val+1))) y := by
  rw [Detour.cell_at,h.2]
  have hh : ((i.val : ZMod n)).val < m := by
    have := L.size
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact i.isLt
  have ht := d.bound (i.val:ZMod n)
  rw [h.2] at ht
  exact of_not_not fun hn ↦ Roof.safe (capped (L:=L) (g:=g) (j:=j) (Y:=Y) (y:=y))
    (i.val:ZMod n) ⟨⟨hh,ht⟩,hn⟩

theorem gain_total (L : Lane n m) (g : Gate) (j : PathGrid b τ) (Y : j.Point) (y : j.Tracks) :
    (∑ d, L.gain g j Y d y) = flag (L.accepts g j Y y) := by
  classical
  by_cases ha : L.accepts g j Y y
  · obtain ⟨d,hd⟩ := (Detour.exists_iff _).mpr ha.2
    rw [flag_yes ha,sum_eq_single d,gain,flag_yes (show L.chosen g j Y d y from ⟨ha.1,hd⟩)]
    · intro k _ hk
      exact flag_no (fun h : L.chosen g j Y k y ↦ hk (Detour.inject (h.2.trans hd.symm)))
    simp
  rw [flag_no ha]
  exact sum_eq_zero fun d _ ↦ flag_no (fun h : L.chosen g j Y d y ↦
    ha ⟨h.1,h.2 ▸ d.fits⟩)

end Lane

end CoulombBEC
