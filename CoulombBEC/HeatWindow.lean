module

public import CoulombBEC.HeatPositive
public import CoulombBEC.Cloud

/-!
# A positive spatial kernel dominated by the cost of smearing one particle
-/

@[expose] public section
noncomputable section
open Finset Real Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ}

/-- Integral of s exp(-s|p|²) from zero to t. This keeps both positivity
in position space and summability on the three-dimensional reciprocal lattice. -/
def shortHeat (ℓ t : ℝ) (p : Wave) :=
  if p = 0 then t^2/2 else
    (1 - (1+t*energy ℓ p)*heat ℓ t p) / energy ℓ p^2

theorem shortHeat_deriv (hℓ : 0 < ℓ) (p : Wave) (t : ℝ) :
    HasDerivAt (fun r ↦ shortHeat ℓ r p) (t * heat ℓ t p) t := by
  by_cases hp : p = 0
  · simp only [hp,shortHeat,↓reduceIte,heat_zero,mul_one]
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    simp
  have ht := hasDerivAt_id' t
  have hh := ((((ht.mul_const (energy ℓ p)).const_add 1).mul
    (ht.neg.mul_const (energy ℓ p)).exp).const_sub 1).div_const (energy ℓ p^2)
  simp only [shortHeat,ite_eq_right hp,heat]
  convert hh using 1
  have := energy_pos hℓ hp
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem shortHeat_comp (hℓ : 0 < ℓ) (p : Wave) :
    profileW ℓ p / 4 ≤ shortHeat ℓ 1 p ∧ shortHeat ℓ 1 p ≤ 4 * profileW ℓ p := by
  by_cases hp : p = 0
  · norm_num [hp,shortHeat,profileW,weight]
  let x := energy ℓ p
  have hx : 0 < x := energy_pos hℓ hp
  have he : (1+x/2)^2 ≤ exp x := by
    rw [show exp x = exp (x/2)^2 by rw [sq,← exp_add];ring_nf]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (x/2)]) _
  have hu : 1 - (1+x)*exp (-x) ≤ x^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (by positivity : 0 ≤ 1+x)]
  have hl : x^2/(2+x)^2 ≤ 1 - (1+x)*exp (-x) := by
    rw [exp_neg, ← div_eq_mul_inv,le_sub_comm]
    rw [show 1 - x^2/(2+x)^2 = (1+x)/(1+x/2)^2 by field_simp;ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) he
  simp only [shortHeat,ite_eq_right hp,heat,one_mul,neg_one_mul]
  change (1/(1+x))^2 / 4 ≤ (1-(1+x)*exp (-x))/x^2 ∧
    (1-(1+x)*exp (-x))/x^2 ≤ 4*(1/(1+x))^2
  constructor
  · rw [le_div_iff₀ (by positivity)]
    rw [show (1/(1+x))^2 / 4 * x^2 = x^2 / (2*(1+x))^2 by field_simp; norm_num]
    refine le_trans ?_ hl
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · by_cases hx' : x ≤ 1
    · refine (div_le_one_of_le₀ hu (by positivity)).trans ?_
      rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      nlinarith
    · have hv : 1-(1+x)*exp (-x) ≤ 1 := sub_le_self _ (by positivity)
      refine (div_le_div_of_nonneg_right hv (by positivity : 0 ≤ x^2)).trans ?_
      field_simp
      nlinarith

theorem pair_short_deriv (hℓ : 0 < ℓ) (t : ℝ)
    (s : Finset (Config N)) (i j : Fin N) (f : Amp N) :
    HasDerivAt (fun u ↦ pairMatrix s (shortHeat ℓ u) i j f f)
      (t * pairMatrix s (heat ℓ t) i j f f) t := by
  unfold pairMatrix
  simp only [mul_sum]
  refine HasDerivAt.fun_sum fun x _ ↦ HasDerivAt.fun_sum fun y _ ↦ ?_
  by_cases he : spectator i j x = spectator i j y
  · simp only [he,↓reduceIte,← mul_assoc]
    exact ((shortHeat_deriv hℓ _ _).mul_const _).mul_const _
  · simp [he,hasDerivAt_const]

theorem shortHeat_bounds (hℓ : 0 < ℓ) (s : Finset (Config N)) (i j : Fin N) (f : Amp N) :
    0 ≤ pairMatrix s (shortHeat ℓ 1) i j f f ∧
    pairMatrix s (shortHeat ℓ 1) i j f f ≤ pairMatrix s (integratedHeat ℓ 1) i j f f := by
  let g (t : ℝ) := pairMatrix s (shortHeat ℓ t) i j f f
  let G (t : ℝ) := pairMatrix s (integratedHeat ℓ t) i j f f
  have hd (u : ℝ) := pair_short_deriv hℓ u s i j f
  have he (u : ℝ) := (pair_integrated_deriv hℓ u s i j f).sub (hd u)
  have step (w z : ℝ → ℝ) (hw : ∀ t, HasDerivAt w (z t) t)
      (hz : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 ≤ z t) : w 0 ≤ w 1 := by
    have hm : MonotoneOn w (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun u _ ↦ (hw u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hw u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [interior_Icc] at hu
      rw [(hw u).deriv]
      exact hz u hu
    exact hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have ha := step g _ hd fun t ht ↦ mul_nonneg ht.1.le (pair_heat_nonneg hℓ ht.1 _ _ _ _)
  have hb := step (G-g) _ he fun t ht ↦
    sub_nonneg.mpr (mul_le_of_le_one_left (pair_heat_nonneg hℓ ht.1 _ _ _ _) ht.2.le)
  have hz : g 0 = 0 := by simp [g,pairMatrix,shortHeat,heat]
  have hu : G 0 = 0 := by simp [G,pairMatrix,integratedHeat,smoothGreen]
  rw [Pi.sub_apply,Pi.sub_apply,hz,hu,sub_zero] at hb
  exact ⟨hz.ge.trans ha, sub_nonneg.mp hb⟩

end CoulombBEC
