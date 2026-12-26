module

public import CoulombBEC.NetworkPerturbation

/-!
# Derivative of the amount drawn from each particle
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}
variable {a' : I → ℝ} {r' : I → J → ℝ} {B : ℝ}

def markRate (a : I → ℝ) (r : I → J → ℝ) (h : J → ℝ) (i : I) :=
  a i * Real.sqrt (tapValue r h i)

def markD (a a' : I → ℝ) (r r' : I → J → ℝ) (h v : J → ℝ) (i : I) :=
  a' i * Real.sqrt (tapValue r h i) +
    a i * ((tapShift r r' h i + tapValue r v i) / (2 * Real.sqrt (tapValue r h i)))

omit [Fintype I] in
theorem tap_increment (hh : ∀ y, 0 < h y) (r : I → J → ℝ) (v : J → ℝ) (i : I) :
    tapValue r v i ^ 2 ≤ tapValue r h i * ∑ y, r i y^2 * (v y^2 / h y) := by
  have he (y) : r i y * Real.sqrt (h y) * (r i y * (v y / Real.sqrt (h y))) =
      r i y^2 * v y := by
    have := Real.sqrt_pos.mpr (hh y)
    field_simp
  simpa only [tapValue,he,mul_pow,div_pow,fun y ↦ Real.sq_sqrt (hh y).le] using
    sum_mul_sq_le_sq_mul_sq univ (fun y ↦ r i y * Real.sqrt (h y))
      (fun y ↦ r i y * (v y / Real.sqrt (h y)))

theorem mark_dom {a b H E S T D : ℝ} (hh : 0 < H)
    (hs : S^2 ≤ 4*H*D) (ht : T^2 ≤ H*E) :
    (b * Real.sqrt H + a * ((S+T)/(2*Real.sqrt H)))^2 ≤
      2*b^2*H + a^2*(4*D+E) := by
  have hh' := Real.sqrt_pos.mpr hh
  have h1 : ((S+T)/(2*Real.sqrt H))^2 ≤ (4*D+E)/2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt hh.le,div_le_iff₀ (by positivity)]
    linarith only [hs,ht,sq_nonneg (S-T)]
  have h2 : (b * Real.sqrt H)^2 = b^2*H := by rw [mul_pow,Real.sq_sqrt hh.le]
  linarith only [h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg a),
    sq_nonneg (b * Real.sqrt H - a * ((S+T)/(2*Real.sqrt H)))]

theorem mark_cost (hh : ∀ y, 0 < h y) (ht : ∀ i, 0 < tapValue r h i)
    (a a' : I → ℝ) (r' : I → J → ℝ) (v : J → ℝ) :
    ∑ i, markD a a' r r' h v i ^2 ≤
      4*tapWork a a' r r' h + ∑ y, intake a r y * (v y^2 / h y) := by
  have he : ∑ y, intake a r y * (v y^2 / h y) =
      ∑ i, a i^2 * ∑ y, r i y^2 * (v y^2 / h y) := by
    simp only [intake,sum_mul,mul_sum,mul_pow,mul_assoc]
    rw [sum_comm]
  rw [he,tapWork,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  refine (mark_dom (a:=a i) (b:=a' i) (ht i)
    (tapShift_sq (fun y ↦ (hh y).le) r r' i) (tap_increment hh r v i)).trans ?_
  have hw : 0 ≤ a i ^2 * (∑ y, r' i y ^2) * tapValue r h i :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)) (ht i).le
  linarith only [hw,mul_nonneg (sq_nonneg (a' i)) (ht i).le]

end CoulombBEC
