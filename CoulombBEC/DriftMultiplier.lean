module

public import CoulombBEC.DriftProbe
public import CoulombBEC.CensusTransport

/-!
# Exponential moment of the sum along one direction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n w : ℕ} [NeZero n]

def charge := 1/(10000*exp 1)

theorem charge_pos : 0 < charge := by unfold charge; positivity

theorem charge_le : charge ≤ 1 := by
  rw [charge,div_le_iff₀ (by positivity)]
  linarith only [add_one_le_exp 1]

theorem charge_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    exp (charge * x) ≤ 1 + 1/10000 * x := by
  apply (exp_linear (mul_nonneg charge_pos.le hx)
    ((mul_le_of_le_one_left hx charge_le).trans hu)).trans_eq
  rw [← mul_assoc,charge,show exp 1*(1/(10000*exp 1)) = 1/10000 by field_simp]

theorem half_exp (a b : ℕ → Floor n) {d : ℕ}
    (hd : d ≤ w+1) (hw : w ≤ n) :
    (𝔼 Y : Draw w, exp (charge * ∑ i ∈ range d, fall (a i) (b i + drift n Y i))) ≤ 2 := by
  let F := fun i (Y : Draw w) z ↦ (1/10000)*probe w (a i) (b i) i Y z
  have hh : ∀ i < d, Quote i (fun j ↦ 1/10000*costRate j) (F i) := by
    intro i hi
    exact ((probe_budget _ _ i).quote (by omega : i ≤ w) hw).scale (by norm_num)
  rw [← uniform_eq]
  apply le_trans _ (plain small_cost hh 0)
  apply uniform_mono
  intro Y
  rw [mul_sum,exp_sum,multiplier]
  apply prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le)
  intro i _
  simp only [F,probe,zero_add,add_zero]
  exact charge_exp (fall_pos _ _).le (fall_le _ _)

end Sway

end CoulombBEC
