module

public import CoulombBEC.RecoveryAgreement

/-!
# Decoding a possible pair using the fixed tests and a common alarm on the real path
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

def levels (r : Rides n m) := sides r.1.level r.2.level

omit [NeZero n] in
theorem levels_injective : Function.Injective (levels (n:=n) (m:=m)) := by
  intro a c e
  exact Prod.ext (Detour.inject (congrFun e false)) (Detour.inject (congrFun e true))

def Feasible (Y : j.Point) (x : j.Tracks) (p : j.Path) (r : Rides n m) :=
  ∃ q, (C.test j Y).top q = levels r ∧
    (C.watch j).Compatible p (C.test j Y) q ((C.test j Y).alarm (fun _ ↦ x))
      (C.exceptional p)

theorem below_of_bound {q : Bool → j.Tracks} (he : (C.test j Y).top q = levels r)
    (hh : ∀ s i, (C.test j Y).top q s i ≤ (C.watch j).high p i) :
    C.Below r p := by
  rw [he] at hh
  exact fun i ↦ ⟨hh false i.val,hh true i.val⟩

theorem Feasible.below {C : Corridor g b n m} (h : C.Feasible Y x p r) : C.Below r p := by
  obtain ⟨q,he,hh⟩ := h
  exact C.below_of_bound he hh.bound

end Corridor

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

variable {u z : j.Tracks}
  (hu : (C.duo D d f h k).Spliced (C.closeSet D d f h k) x y u)

omit [NeZero m] in
theorem end_frozen (a : Fin b.N) :
    j.Frozen {C.tag,a} (j.secondEnd Y C.tag a C.dest D.dest) Y := by
  intro i hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  rw [secondEnd,Function.update_of_ne hi.2,Function.update_of_ne hi.1]

theorem recoverable (hg : g.Scale b) (a : Fin b.N) (hp : C.Possible D d f u) :
    (C.corridor D).Feasible Y u (C.reconstructed D a u) (d,f) := by
  obtain ⟨r,s,l,h,k,x,y,hu,hx,hy⟩ := hp
  let M := C.corridor D
  let p := C.reconstructed D a u
  have he : (M.test j Y).top (sides x y) = Corridor.levels (d,f) := by
    funext w
    cases w
    · exact hx.2.symm
    exact hy.2.symm
  have hf := C.few D d f h k hu
  have hc : ({C.tag,a} : Finset (Fin b.N)).card ≤ 2 :=
    le_trans (card_insert_le ..) (by simp)
  have hr : M.Below (d,f) p :=
    M.below_of_bound he fun w i ↦ (hf.lift hg hc (C.end_frozen D a) w i).trans
      ((M.watch j).top_le p w i)
  refine ⟨_,he,hf.compatible hg hc (C.end_frozen D a) _ ?_⟩
  intro i hh hn w k' hk ha v hv
  let t : Fin m := ⟨i.val,ha.1⟩
  have ht : (t.val:ZMod n) = i := by simp [t]
  have hu' : M.height p t = (M.watch j).high p i := by rw [Corridor.height,ht]
  exact C.agree D d f h k hu p hr t (by rw [hu']; exact hh) (by rw [ht]; exact hn)
    w k' (by rw [hu']; exact hk) v hv

end PathGrid.Crossing

end CoulombBEC
