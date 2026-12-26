module

public import CoulombBEC.PathKernel

/-!
# Time reversal and exact cancellation of logarithmic endpoint terms
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} {n : ℕ}

def backPath : Equiv.Perm (Fin n → A) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := funext fun i ↦ by simp
  right_inv x := funext fun i ↦ by simp

theorem bridge_reverse {p : A → A → ℝ} (hp : ∀ x y, p x y = p y x)
    (W f : A → ℝ) (x : Fin (n+2) → A) :
    bridgeChain p W f f (backPath x) = bridgeChain p W f f x := by
  have hw : (∏ i : Fin n, W ((backPath x) i.castSucc.succ)) =
      ∏ i : Fin n, W (x i.castSucc.succ) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    change W (x i.castSucc.succ.rev) = _
    rw [Fin.rev_succ,Fin.rev_castSucc,Fin.succ_castSucc,Fin.revPerm_apply]
  have he : (∏ i : Fin (n+1), p ((backPath x) i.succ) ((backPath x) i.castSucc)) =
      ∏ i : Fin (n+1), p (x i.succ) (x i.castSucc) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i ↦ ?_
    change p (x i.succ.rev) (x i.castSucc.rev) = _
    rw [Fin.rev_succ,Fin.rev_castSucc,Fin.revPerm_apply,hp]
  rw [bridgeChain,bridgeChain,bridge_factor,bridge_factor,hw,he]
  change f (x (Fin.rev 0)) * _ * f (x (Fin.last (n+1)).rev) = _
  rw [Fin.rev_zero,Fin.rev_last]
  ring

variable {b : Box} {τ E : ℝ}

theorem PathGrid.reverse (j : PathGrid b τ) (hτ : 0 < τ) (y : j.Path) :
    j.weight E (backPath y) = j.weight E y :=
  bridge_reverse (grid_free_symmetric b.side_pos (j.step_pos hτ)) _ _ _

theorem PathGrid.same_ends (j : PathGrid b τ) (E : ℝ) (hτ : 0 < τ) (H : j.Point → ℝ) :
    j.average E (fun y ↦ H (j.start y)) = j.average E (fun y ↦ H (j.finish y)) := by
  refine Fintype.expect_equiv backPath _ _ fun y ↦ ?_
  change j.weight E y * H (j.start y) = j.weight E (backPath y) * H (y (Fin.last (j.n+1)).rev)
  rw [j.reverse hτ,Fin.rev_last]
  rfl

end CoulombBEC
