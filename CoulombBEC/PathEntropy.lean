module

public import CoulombBEC.ReverseTime
public import CoulombBEC.ProbeChange

/-!
# Density ratio of a path against independent backward heat transitions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ}

namespace PathGrid

variable (j : PathGrid b τ)

def freePath (y : j.Path) :=
  ∏ i : Fin (j.n+1), gridFree b.side j.s j.m (y i.succ) (y i.castSucc)

def comparison (y : j.Path) := j.u (j.finish y)^2 * j.freePath y

def pathCost (E : ℝ) :=
  j.average E (fun y ↦ log (j.weight E y / j.comparison y))

theorem free_pos (hτ : 0 < τ) (y : j.Path) : 0 < j.freePath y :=
  prod_pos fun _ _ ↦ grid_free_pos b.side_pos (j.step_pos hτ) _ _

theorem contrast (hj : j.Valid E) (hτ : 0 < τ) (y : j.Path) :
    log (j.weight E y / j.comparison y) =
      log (j.u (j.start y)) - log (j.u (j.finish y)) +
      j.s * ∑ i : Fin j.n, (E - cappedEnergy b j.cap (meshConfig (y i.castSucc.succ))) := by
  have h₁ := hj.1.pos (j.start y)
  have h₂ := hj.1.pos (j.finish y)
  have hf := j.free_pos hτ y
  rw [← log_div h₁.ne' h₂.ne',← log_exp (j.s * _),← log_mul
    (div_pos h₁ h₂).ne' (exp_pos _).ne',mul_sum,exp_sum]
  congr 1
  unfold weight ensemble bridgeChain comparison
  rw [bridge_factor]
  change j.u (j.start y) * ((∏ i : Fin j.n, exp (j.s * (E -
      cappedEnergy b j.cap (meshConfig (y i.castSucc.succ))))) * j.freePath y) *
        j.u (j.finish y) / _ = _
  field_simp

theorem avg_sub (E : ℝ) (G H : j.Path → ℝ) :
    j.average E (fun y ↦ G y - H y) = j.average E G - j.average E H := by
  simp only [average,mul_sub,expect_sub_distrib]

theorem pathCost_eq (hj : j.Valid E) (hτ : 0 < τ) :
    j.pathCost E = j.s * ∑ i : Fin j.n, j.average E (fun y ↦
      E - cappedEnergy b j.cap (meshConfig (y i.castSucc.succ))) := by
  unfold pathCost
  simp_rw [j.contrast hj hτ]
  rw [avg_add,avg_sub,j.same_ends E hτ (fun x ↦ log (j.u x)),sub_self,zero_add,avg_scale]
  exact congrArg (j.s * ·) (j.avg_sum E (fun (i : Fin j.n) y ↦ E - cappedEnergy b j.cap
    (meshConfig (y i.castSucc.succ))))

end PathGrid

end CoulombBEC
