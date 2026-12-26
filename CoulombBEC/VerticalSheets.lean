module

public import CoulombBEC.ProjectedArea

/-!
# Two coarse periodic tracks with a vertical coordinate for the detours
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

abbrev Plane (n : ℕ) := Fin 2 → ZMod n

structure Lane (n m : ℕ) where
  trace : ℕ → Plane n
  size : m+1 ≤ n/2
  step : ∀ i, i ≤ m → ∀ a, axisGap (trace i a) (trace (i+1) a) ≤ 3

namespace Lane

variable {n m : ℕ}

def lifted (L : Lane n m) (i k : ℕ) : Cell n :=
  ![(i:ZMod n), L.trace i 0 + k,L.trace i 1]

def atNode (L : Lane n m) (p : Roof.Node n) := L.lifted (p.1.val+1) p.2
def entry (L : Lane n m) := L.lifted 0 0
def exitCell (L : Lane n m) := L.lifted (m+1) 0

variable [NeZero n]

def screen (L : Bool → Lane n m) : Roof.Screen n where
  width := m
  height := n/2
  center s p := meshSite ((L s).atNode p)

theorem cast_distinct {i k : ℕ} (hi : i ≤ n/2) (hk : k ≤ n/2)
    (he : (i:ZMod n) = k) : i = k := by
  have hn := NeZero.pos n
  have hh := congrArg ZMod.val he
  rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hh
  exact hh

theorem node_first (L : Lane n m) (p : Roof.Node n) :
    L.atNode p 0 = p.1+1 := by simp [atNode,lifted]

theorem node_unique (L : Lane n m) {p q : Roof.Node n} (hp : p.2 < n/2)
    (hq : q.2 < n/2) (h : L.atNode p 0 = L.atNode q 0) (he : L.atNode p 1 = L.atNode q 1) :
    p = q := by
  rw [node_first,node_first] at h
  have hx := add_right_cancel h
  change L.trace (p.1.val+1) 0 + (p.2:ZMod n) = L.trace (q.1.val+1) 0 + (q.2:ZMod n) at he
  rw [hx] at he
  exact Prod.ext hx (cast_distinct hp.le hq.le (add_left_cancel he))

def chart (L : Bool → Lane n m) (S : Finset (Roof.Point n)) (x : ↥S) :=
  (L x.val.1).atNode x.val.2

theorem two_sheets (L : Bool → Lane n m) (S : Finset (Roof.Point n)) (hs : S ⊆ (screen L).zone) :
    CellChart (chart L S) (fun x ↦ x.val.1) := by
  intro i k h
  have hi : i.val.2.2 < n/2 := (Roof.Screen.mem_zone.mp (hs i.property)).2
  have hk : k.val.2.2 < n/2 := (Roof.Screen.mem_zone.mp (hs k.property)).2
  obtain ⟨h₁,hh⟩ := Prod.mk.inj h
  obtain ⟨ha,hb⟩ := Prod.mk.inj hh
  change i.val.1 = k.val.1 at h₁
  unfold chart at ha hb
  rw [h₁] at ha hb
  exact Subtype.ext (Prod.ext h₁ ((L _).node_unique hi hk ha hb))

end Lane

namespace Lane

variable {n m : ℕ} [NeZero n] {b : Box} {g : Gate} (L : Bool → Lane n m)

theorem injection {S : Finset (Roof.Point n)} (hs : S ⊆ (screen L).zone)
    (hp : (S : Set (Roof.Point n)).Pairwise Roof.Apart) : Function.Injective (chart L S) := by
  intro i k h
  by_contra hn
  have ha := hp i.property k.property (show i.val ≠ k.val from mt Subtype.ext hn)
  have hh : i.val.2.1 = k.val.2.1 := by
    have he := congrFun h 0
    unfold chart at he
    rw [node_first,node_first] at he
    exact add_right_cancel he
  exact hn (two_sheets L S hs (Prod.ext (ha.resolve_left (not_not.mpr hh))
    (Prod.ext (congrFun h 0) (congrFun h 1))))

theorem sparse (hL : 50 ≤ g.L) (hl : 2*g.radius < b.side/n) :
    (screen L).Sparse b g := by
  have hr := g.radius_floor
  have he : 1 ≤ b.side/n := by linarith
  constructor
  · intro S hs hp
    have hu : 2*g.R < b.side/n := by unfold Gate.radius at hl; linarith
    exact cells_wide b.side_pos hu (injection L hs hp)
  intro S hs _
  exact (two_sheets L S hs).area b.side_pos he hL

end Lane

end CoulombBEC
