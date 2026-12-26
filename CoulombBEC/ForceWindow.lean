module

public import CoulombBEC.ProjectionKernel
public import CoulombBEC.Electric

/-!
# A compact Lipschitz cutoff on transfers, including its reflected support
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

variable {ℓ P : ℝ} {p q : Wave}

def forceTaper (ℓ P : ℝ) (q : Wave) := max 0 (1 - energy ℓ q / P^2)

def projected (ℓ P : ℝ) (p q : Wave) :=
  projectionK ℓ p q * forceTaper ℓ P q

def forceCoeff (ℓ P : ℝ) (p q : Wave) :=
  projected ℓ P p q + projected ℓ P p (p-q)

@[simp] theorem forceCoeff_flip (ℓ P : ℝ) (p q : Wave) :
    forceCoeff ℓ P p (p-q) = forceCoeff ℓ P p q := by
  simp [forceCoeff,add_comm]

@[simp] theorem projected_zero (ℓ P : ℝ) (p : Wave) : projected ℓ P p 0 = 0 := by
  simp [projected,projectionK]

@[simp] theorem projected_neg (ℓ P : ℝ) (p q : Wave) :
    projected ℓ P p (-q) = -projected ℓ P p q := by
  simp [projected,projectionK,forceTaper]
  ring

theorem projected_self (hℓ : 0 < ℓ) (P : ℝ) (hp : p ≠ 0) :
    projected ℓ P p p = forceTaper ℓ P p := by
  have := energy_pos hℓ hp
  rw [projected,projectionK,twiceDot_self,div_self (by positivity),one_mul]

theorem forceTaper_bounds (ℓ P : ℝ) (q : Wave) :
    0 ≤ forceTaper ℓ P q ∧ forceTaper ℓ P q ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one
    (sub_le_self _ (div_nonneg (energy_nonneg _ _) (sq_nonneg _)))⟩

theorem forceTaper_support (hP : 0 < P) {q : Wave} (h : P^2 ≤ energy ℓ q) :
    forceTaper ℓ P q = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity : 0 < P^2)).mpr h))

theorem forceTaper_diff (hP : 0 < P) (p q : Wave)
    (hq : energy ℓ q ≤ 4*P^2) (hr : energy ℓ (p-q) ≤ 4*P^2) :
    P^2 * (forceTaper ℓ P q - forceTaper ℓ P (p-q))^2 ≤ 16 * energy ℓ p := by
  have he : |forceTaper ℓ P q - forceTaper ℓ P (p-q)| ≤
      |(energy ℓ q - energy ℓ (p-q))/P^2| := by
    let x := energy ℓ q / P^2
    let y := energy ℓ (p-q) / P^2
    rw [sub_div]
    change |max 0 (1-x) - max 0 (1-y)| ≤ |x-y|
    rcases le_total 0 (1-x) with hx|hx <;> rcases le_total 0 (1-y) with hy|hy <;>
      simp only [max_eq_left,max_eq_right,hx,hy] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]
  have hu := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,sq_abs,div_pow,le_div_iff₀ (by positivity)] at hu
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < P^2)).mp
  nlinarith only [hu,radius_difference_sq ℓ p q,
    mul_le_mul_of_nonneg_left (add_le_add hq hr) (energy_nonneg ℓ p)]

theorem forceCoeff_bound (hℓ : 0 < ℓ) (hP : 0 < P)
    (hq : q ≠ 0) (hr : p-q ≠ 0)
    (hu : energy ℓ q ≤ 4*P^2) (hv : energy ℓ (p-q) ≤ 4*P^2) :
    energy ℓ q * energy ℓ (p-q) * forceCoeff ℓ P p q ^ 2 ≤ 130 * energy ℓ p ^ 2 := by
  let a := projectionK ℓ p q
  let b := projectionK ℓ p (p-q)
  let x := forceTaper ℓ P q
  let y := forceTaper ℓ P (p-q)
  have he : forceCoeff ℓ P p q = (a+b)*y + a*(x-y) := by
    unfold forceCoeff projected a b x y
    ring
  have h₁ : energy ℓ q * energy ℓ (p-q) * ((a+b)*y)^2 ≤ energy ℓ p ^ 2 := by
    rw [mul_pow,← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (energy_nonneg _ _) (energy_nonneg _ _))
      (sq_nonneg _)) (pow_le_one₀ (forceTaper_bounds _ _ _).1 (forceTaper_bounds _ _ _).2)).trans
        (pair_projection hℓ hq hr)
  have h₂ : energy ℓ q * energy ℓ (p-q) * (a*(x-y))^2 ≤ 64 * energy ℓ p ^ 2 := by
    have hi : energy ℓ (p-q) * (x-y)^2 ≤ 64 * energy ℓ p := by
      have hx := forceTaper_diff hP p q hu hv
      have hj := mul_le_mul_of_nonneg_right hv (sq_nonneg (x-y))
      change P^2 * (x-y)^2 ≤ 16 * energy ℓ p at hx
      linarith only [hx,hj]
    exact (le_of_eq (show _ = (energy ℓ q * a^2) * (energy ℓ (p-q) * (x-y)^2) by ring)).trans
      ((mul_le_mul (projection_sq hℓ p q) hi
        (mul_nonneg (energy_nonneg _ _) (sq_nonneg _)) (energy_nonneg _ _)).trans_eq (by ring))
  rw [he]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (sq_sum_bound ((a+b)*y) (a*(x-y)))
    (mul_nonneg (energy_nonneg ℓ q) (energy_nonneg ℓ (p-q)))]

end CoulombBEC
