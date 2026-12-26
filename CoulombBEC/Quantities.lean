module

public import CoulombBEC.Bootstrap

/-!
# Positivity of the constants appearing in the quantitative statements
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

theorem slopeCost_pos : 0 < slopeCost :=
  mul_pos (mul_pos (by norm_num) staticConstant_pos) shellConstant_pos

theorem trialCost_pos (m : ℕ) : 0 < trialCost m := by
  have := shellConstant_pos
  unfold trialCost
  positivity

theorem dyadic_pos (m : ℕ) : 0 < dyadic m := pow_pos (by norm_num) _

theorem foldyError_pos {d : ℝ} (hd : 0 < d) (m : ℕ) : 0 < foldyError d m :=
  add_pos (mul_pos shellConstant_pos (dyadic_pos _)) (div_pos (trialCost_pos _) hd)

theorem energyConstant_pos : 0 < energyConstant := by
  have := shellConstant_pos
  unfold energyConstant
  positivity

theorem staticRate_pos : 0 < staticRate := by
  have := energyConstant_pos
  have := shellConstant_pos
  have := slopeCost_pos
  unfold staticRate
  positivity

theorem variationConstant_pos : 0 < variationConstant :=
  add_pos energyConstant_pos (mul_pos (by norm_num) (add_pos shellConstant_pos slopeCost_pos))

theorem numberConstant_pos : 0 < numberConstant :=
  mul_pos (by norm_num) (add_pos (add_pos shellConstant_pos
    (div_pos staticConstant_pos (by norm_num))) variationConstant_pos)

theorem balanceConstant_pos : 0 < balanceConstant :=
  add_pos variationConstant_pos (mul_pos (mul_pos (by norm_num) shellConstant_pos) numberConstant_pos)

theorem logConstant_pos : 0 < logConstant := by
  have := shellConstant_pos
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold logConstant
  positivity

theorem responseConstant_pos : 0 < responseConstant := by
  have := logConstant_pos
  have := staticConstant_pos
  have := slopeCost_pos
  have := shellConstant_pos
  unfold responseConstant
  positivity

end CoulombBEC
