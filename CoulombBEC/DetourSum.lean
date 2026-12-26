module

public import CoulombBEC.UniqueCharge

/-!
# All detours are included, with a unit leading coefficient for distinct labels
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

open Roof Corridor

variable {p : j.Path} {U : Finset (Roof.Node n)} {u : j.Tracks}

theorem joint_upper (hτ : 0 < τ) (hg : g.Scale b) (a : Fin b.N) (u : j.Tracks) :
    C.joint D a u ≤ j.leading C.tag D.tag u +
      C.extra D * (C.corridor D).overrun (C.tag = D.tag) (C.reconstructed D a u) := by
  let A := C.corridor D
  let p := C.reconstructed D a u
  obtain ⟨U,hs,hu,hn,hc⟩ := (A.watch j).cover_sites A.risk_nn p
  have hr : A.Recorded p U := ⟨hn,hc⟩
  have hv : ∀ v ∈ U, 0 < v.2 := fun v hx ↦ (Roof.at_site.mp (hs hx)).2.1
  let F := fun r : Rides n m ↦ C.dual D r.1 r.2 a u
  have he (r : Rides n m) (hh : F r ≠ 0) : C.Possible D r.1 r.2 u :=
    of_not_not fun hf ↦ hh (C.dual_zero D r.1 r.2 a hf)
  have hh : (∑ r, F r) = C.joint D a u := Fintype.sum_prod_type F
  rw [← hh]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (A.overrun_leaves (C.tag = D.tag) hτ hr hu hs) (C.extra_pos D).le) _)
  exact A.marked_sum (Y:=Y) (x:=u) hτ hr hv (C.tag = D.tag) (j.leading_nn ..) (C.extra_pos D).le
    (fun r hh ↦ C.recoverable D r.1 r.2 hg a (he r hh))
    (fun r hh ↦ C.code_bound D r.1 r.2 hτ hg a (he r hh) hr hv)

theorem score_product {e : ℝ} (he : j.Valid e) (hτ : 0 < τ) (hl : 1 < b.side/2)
    (hj : j.Prepared g.t g.tube g.tube (movementPrice g.tube g.pairLevel)) (hg : g.Scale b) :
    j.flux e Y (fun x ↦ C.score e x * D.score e x) ≤
      ∑ a ∈ C.partners D, j.flux e (j.secondEnd Y C.tag a C.dest D.dest) (fun u ↦
        j.leading C.tag D.tag u + C.extra D *
          (C.corridor D).overrun (C.tag = D.tag) (C.reconstructed D a u)) :=
  (C.score_bound D he hτ hl hj).trans (sum_le_sum fun a _ ↦
    flux_mono he hτ (C.joint_upper D hτ hg a))

end PathGrid.Crossing

end CoulombBEC
