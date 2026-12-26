module

public import CoulombBEC.RecoveryLabels

/-!
# The two tests agree with the reconstructed track on every unrecorded active column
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

include hu in
theorem agree (p : j.Path) (hr : (C.corridor D).Below (d,f) p) (i : Fin m)
    (hh : 0 < (C.corridor D).height p i) (hn : ¬(C.corridor D).exceptional p i.val)
    (w : Bool) (a : ℕ) (ha : a ≤ (C.corridor D).height p i)
    (v : Fin b.N)
    (hv : v ∈ j.binAt Y g.radius (meshSite ((sides C.lane D.lane w).lifted (i.val+1) a))) :
    sides x y w v = u v := by
  let X := C.duo D d f h k
  have hs : g.zone < (C.corridor D).sep (d,f) (i.val+1) := by
    have he := (C.corridor D).remote hr hh hn
    linarith only [he,g.zone_le,g.tube_large]
  have ht (e : l v = i.val+1) : v ∉ C.closeSet D d f h k := by
    intro hk
    have hh := (Pairing.mem_strip.mp hk).2
    rw [e] at hh
    exact not_lt_of_ge hh hs
  cases w
  · by_cases hc : v ∈ X.one.labels
    · refine (hu.kept₁ _ (mem_sdiff.mpr ⟨hc,ht ?_⟩)).symm
      rw [(C.occupant d C.lane i a hv hc).1,h.chosen]
    have he : v ∉ X.labels := by
      intro he
      have hd := (mem_union.mp he).resolve_left hc
      exact (C.corridor D).disjoint hh hn ha (hr i).2 (D.occupant f C.lane i a hv hd).2
    exact hu.outside₁ _ he
  by_cases hd : v ∈ X.two.labels
  · refine (hu.kept₂ _ (mem_sdiff.mpr ⟨hd,ht ?_⟩)).symm
    rw [(D.occupant f D.lane i a hv hd).1,k.chosen]
  have he : v ∉ X.labels := by
    intro he
    have hc := (mem_union.mp he).resolve_right hd
    exact (C.corridor D).disjoint hh hn (hr i).1 ha (C.occupant d D.lane i a hv hc).2.symm
  exact hu.outside₂ _ he

end PathGrid.Crossing

end CoulombBEC
