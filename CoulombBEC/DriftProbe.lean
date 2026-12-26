module

public import CoulombBEC.TransverseAnnuli
public import CoulombBEC.TileMultiplier
public import CoulombBEC.TileRateSum

/-!
# A drifting path observed from an arbitrary fixed transverse path
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n w : ℕ} [NeZero n]

def probe (w : ℕ) (a b : Floor n) (i : ℕ) : Score w n :=
  fun Y z ↦ fall a (b + drift n Y i + z)

theorem probe_budget (a b : Floor n) (i : ℕ) :
    Budget i 1 65 (probe w a b i) where
  early p hp Y u z := by rw [probe,probe,drift_early _ _ _ _ (by omega)]
  late p hp Y u z := by
    rw [probe,probe,drift_done _ _ _ _ hp]
    congr 1
    abel
  nn Y z := (fall_pos _ _).le
  cap Y z := fall_le _ _
  mass Y p r hr := image_mass (k:=p.1.val)
    (r:=fun u ↦ b + drift n Y i + r u)
    (fun _ _ he ↦ hr (add_left_cancel he)) (by simp [Token]) a

def costRate := rate 1 65

theorem rate_pos (i : ℕ) : 0 ≤ costRate i := rate_nn zero_le_one (by norm_num) _

theorem rate_series : Summable costRate := summable_rate zero_le_one (by norm_num)

theorem probe_decay (a b : Floor n) {i : ℕ} (hi : i ≤ w) (hw : w ≤ n) :
    (𝔼 Y : Draw w, fall a (b + drift n Y i)) ≤ costRate i := by
  have h := ((probe_budget a b i).quote hi hw).after (v:=0) (j:=0) le_rfl
    (Nat.zero_le _) (fun _ ↦ 1) 0 (fun _ ↦ zero_le_one) (fun _ _ _ _ ↦ rfl)
  rw [← uniform_eq]
  simpa only [fixAt,probe,drift_zero,sub_zero,add_zero,one_mul,uniform_const,mul_one,
    Nat.sub_zero,costRate] using h

theorem small_cost : Cost (fun i ↦ (1/10000) * costRate i) 2 := by
  refine ⟨zero_le_two,fun d ↦ ?_⟩
  rw [← mul_sum]
  unfold costRate
  linarith only [total_rate zero_le_one (show (0:ℝ) ≤ 65 by norm_num) d]

end Sway

end CoulombBEC
