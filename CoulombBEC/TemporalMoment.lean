module

public import CoulombBEC.TimeDensity
public import CoulombBEC.WeightedExponent

/-!
# Changing field and local density in a common exponential estimate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] [Nonempty Q] {b : Box} {τ L A : ℝ}
    {F : FieldFn b.N} {f : Amp b.N} {z : Q → Site} {t : Finset Space}

def temporalFee (p : Pricing) (t : Finset Space) (L A : ℝ) :=
  4 + max (2*A * pilePrice p L) (updatePrice p t L (2*A))

def PathGrid.probeLoad (j : PathGrid b τ) (t : Finset Space) (x : Site)
    (k : Fin (j.n+2)) (y : j.Path) :=
  localDensity b x (j.cloud y k) + j.changes t x k y

theorem exp_double_split (x y : ℝ) : exp (x+y) ≤ exp (2*x) + exp (2*y) := by
  rcases le_total x y with he | he
  · exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le

theorem temporal_sum (x y k : ℝ) (hk : 1 ≤ k) :
    3*exp (x*k) + exp (y*k) ≤ exp ((4+max x y)*k) := by
  have h₀ := zero_le_one.trans hk
  have ha := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left x y) h₀)
  have hb := exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right x y) h₀)
  rw [add_mul,exp_add]
  have hh : 4 ≤ exp (4*k) := by linarith only [hk,add_one_le_exp (4*k)]
  linarith only [ha,hb,mul_le_mul_of_nonneg_right hh (exp_pos (max x y * k)).le]

theorem Ground.temporal_moment (h : Ground b f) (hF : RealWave F f)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hz : ApartSites b.side z)
    (ha : AreaCount b.side L z) (hn : ProbeNet t) (hA : 0 ≤ A) (hd' : 2*A ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ k : Fin (j.n+2),
      j.average (form b.side f) (fun y ↦ exp (A * ∑ q, j.probeLoad t (z q) k y)) ≤
        exp (temporalFee p t L A * Fintype.card Q) := by
  have hp := mul_nonneg zero_le_two hA
  filter_upwards [h.time_density hF p hl hd ha hp hd' hτ ht,h.bottom.changes p hl hd hz ha hn hp hτ ht,
    grid_ready b τ (form b.side f) F] with j hm hc hj k
  let Y := fun y ↦ ∑ q, j.changes t (z q) k y
  let X := fun y ↦ ∑ q, localDensity b (z q) (j.cloud y k)
  refine le_trans (b:=j.average (form b.side f) (fun y ↦ exp (2*A * X y) + exp (2*A * Y y)))
    (hj.1.1.mono hτ ?_) ?_
  · intro y
    simp only [PathGrid.probeLoad,sum_add_distrib,mul_add,mul_assoc]
    exact exp_double_split _ _
  · rw [j.avg_add]
    exact (add_le_add (hm k) (hc k)).trans (temporal_sum _ _ _
      (by exact_mod_cast Fintype.card_pos (α:=Q)))

end CoulombBEC
