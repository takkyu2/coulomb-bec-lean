module

public import CoulombBEC.IntegratedCharge

/-!
# Controlling a shorter heat test by the original charge budget
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ P : ℝ}

theorem integrated_rescale (ℓ : ℝ) (hP : 0 < P) (p : Wave) :
    integratedHeat (P*ℓ) 1 p = P^2 * integratedHeat ℓ (1/P^2) p := by
  by_cases hp : p = 0
  · simp only [integratedHeat,ite_eq_left hp]
    field_simp
  simp only [integratedHeat,ite_eq_right hp,green_rescale ℓ hP,smoothGreen,energy_rescale ℓ hP]
  rw [show -(1:ℝ)*(energy ℓ p/P^2) = -(1/P^2)*energy ℓ p by ring]
  ring

theorem shorter_pair (hℓ : 0 < ℓ) (hP : 1 ≤ P)
    (s : Finset (Config N)) (i j : Fin N) (f : Amp N) :
    pairMatrix s (shortHeat (P*ℓ) 1) i j f f ≤
      P^2 * pairMatrix s (integratedHeat ℓ 1) i j f f := by
  have hp := zero_lt_one.trans_le hP
  refine (shortHeat_bounds (mul_pos hp hℓ) s i j f).2.trans ?_
  have ht : pairMatrix s (integratedHeat (P*ℓ) 1) i j f f =
      P^2 * pairMatrix s (integratedHeat ℓ (1/P^2)) i j f f := by
    simp only [pairMatrix,integrated_rescale ℓ hp,mul_sum]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    split <;> ring
  let g (u : ℝ) := pairMatrix s (integratedHeat ℓ u) i j f f
  have hd (u : ℝ) := pair_integrated_deriv hℓ u s i j f
  have hm : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [interior_Ici] at hu
    rw [show deriv g u = _ from (hd u).deriv]
    exact pair_heat_nonneg hℓ hu s i j f
  rw [ht]
  exact mul_le_mul_of_nonneg_left (hm (Set.mem_Ici.mpr (by positivity)) zero_le_one
    ((div_le_one (by positivity)).mpr (one_le_pow₀ hP))) (sq_nonneg _)

theorem shorter_charge (hℓ : 0 < ℓ) (hP : 1 ≤ P)
    (s : Finset (Config N)) (i : Fin N) (f : Amp N) :
    charge s (P*ℓ) i f ≤ P^2 * integralCharge s ℓ i f := by
  rw [charge,integralCharge,mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  split
  · rw [mul_zero]
  exact shorter_pair hℓ hP s i j f

end CoulombBEC
