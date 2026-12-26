module

public import CoulombBEC.AttachedSite

/-!
# Uniform gradient estimates for the two-centre and anchored bumps
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ s R : ℝ} {i j : Fin N} {z : Site} {X : Torus N}

def reached (ℓ s : ℝ) (z : Site) := if siteRadius ℓ z ≤ s then (1:ℝ) else 0
def ballBump (ℓ s : ℝ) (z : Site) := cutProfile s (siteRadius ℓ z)
def sampleBump (ℓ s : ℝ) (i : Fin N) (z : Site) (X : Torus N) :=
  ballBump ℓ s (site X i - z)
def bumpExpense (s : ℝ) := ∑ a, (supShape (partial3 a bumpShape) / s)^2

theorem bumpExpense_nn (s : ℝ) : 0 ≤ bumpExpense s := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem reached_nn (ℓ s : ℝ) (z : Site) : 0 ≤ reached ℓ s z := by unfold reached; split <;> norm_num

theorem ballBump_cont (hs : 0 < s) (ℓ : ℝ) : Continuous (ballBump ℓ s) :=
  (cut_flat hs).smooth.continuous.comp (siteRadius_cont ℓ)

theorem ballBump_sq (hs : 0 < s) (z : Site) :
    ballBump ℓ s z ^2 ≤ reached ℓ s z := by
  unfold reached ballBump
  split
  · exact pow_le_one₀ unitCore.nonneg unitCore.le_one
  · rename_i hz
    simp [cut_zero hs (le_of_not_ge hz)]

theorem bump_gradient (hl : 0 < ℓ) (hs : 0 < s) (hr : s < ℓ/2)
    (i j : Fin N) (X : Torus N) :
    realDir ℓ (scaledShape ℓ s i j bumpShape) X ≤
      2*bumpExpense s * reached ℓ s (relativeSite i j X) := by
  unfold reached
  split
  next hx =>
    have he (a : Axis N) :
        (axisD ℓ a (scaledShape ℓ s i j bumpShape) X)^2 ≤
          |pairSign i j a.1| * (supShape (partial3 a.2 bumpShape) / s)^2 := by
      rw [bump_local.d_scaled hl hs hr,Pi.smul_apply,smul_eq_mul]
      have h := (bump_local.next a.2).sup (s⁻¹ • liftPair ℓ i j X)
      rw [Real.norm_eq_abs] at h
      have hp : pairSign i j a.1 ^2 = |pairSign i j a.1| := by
        unfold pairSign
        split_ifs <;> norm_num
      rw [mul_pow,div_pow,hp,div_pow]
      rw [div_mul_eq_mul_div,← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (h.trans (le_abs_self _))) (abs_nonneg _))
        (sq_nonneg _)
    refine (sum_le_sum (s:=univ) fun a _ ↦ he a).trans ?_
    simp only [Fintype.sum_prod_type,← mul_sum,← sum_mul,bumpExpense,mul_one]
    exact mul_le_mul_of_nonneg_right (pairSign_sum i j) (bumpExpense_nn s)
  next hx =>
    have he (a) := (axisD_congr (bump_local.outside hl hs (lt_of_not_ge hx)) ℓ a).eq_of_nhds
    have h0 (a : Axis N) : axisD ℓ a (0 : Torus N → ℝ) = 0 := axisD_const _ _ _
    simp [realDir,he,h0]

theorem sampleBump_eq (hl : 0 < ℓ) (hs : 0 < s) (i : Fin N) (z : Site) :
    sampleBump ℓ s i z = anchored i z (scaledShape ℓ s 0 1 bumpShape) := by
  funext X
  rw [anchored,bump_value hl hs,sep,frame_rel]
  rfl

theorem sampleBump_smooth (hl : 0 < ℓ) (hs : 0 < s) (hr : s < ℓ/2) (i : Fin N) (z : Site) :
    BoxSmooth ℓ (sampleBump ℓ s i z) := by
  rw [sampleBump_eq hl hs]
  exact (bump_local.scaled hl hs hr _ _).anchor hl _ _

theorem anchor_price (ℓ : ℝ) (G : Torus 2 → ℝ) (i : Fin N) (z : Site) (X : Torus N) :
    realDir ℓ (anchored i z G) X ≤ realDir ℓ G (siteFrame (site X i) z) := by
  simp only [realDir,Fintype.sum_prod_type,anchor_D]
  rw [sum_eq_single i]
  · simp only [ite_true]
    exact single_le_sum (f:=fun j : Fin 2 ↦ ∑ a, (axisD ℓ (j,a) G (siteFrame (site X i) z) )^2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ 0)
  · intro j _ hj
    simp [hj]
  · simp

theorem sampleBump_cost (hl : 0 < ℓ) (hs : 0 < s) (hr : s < ℓ/2)
    (i : Fin N) (z : Site) (X : Torus N) :
    realDir ℓ (sampleBump ℓ s i z) X ≤ 2*bumpExpense s * reached ℓ s (site X i - z) := by
  rw [sampleBump_eq hl hs]
  refine (anchor_price ..).trans ?_
  simpa only [frame_rel] using bump_gradient hl hs hr 0 1 (siteFrame (site X i) z)

end CoulombBEC
