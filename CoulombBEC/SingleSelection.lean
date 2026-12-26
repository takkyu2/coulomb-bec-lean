module

public import CoulombBEC.LocalMotionCap
public import CoulombBEC.MovingCloudCost

/-!
# Selecting a single distribution of orbital centers, with its full gradient cost
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {J : Type} [Fintype J] {ℓ : ℝ}
    {M : Torus N → ℝ} {R : Torus N → J → ℝ} {x : Axis N} {X : Torus N}

def singleMove (M : Torus N → ℝ) (R : Torus N → J → ℝ) :
    Decision J → Torus N → ℝ
  | none => fun Y ↦ Real.sqrt (1 - M Y^2)
  | some (.inl y) => fun Y ↦ M Y * R Y y
  | some (.inr _) => fun _ ↦ 0

omit [Fintype J] in
theorem single_draw (hp : M X^2 ≤ 1/2) (v : Decision J) :
    singleMove M R v X ^2 = localMotion 0 (M X) (R X) v := by
  have hh : 0 ≤ 1 - M X^2 := by linarith only [hp]
  rcases v with _|(_|_) <;> simp [singleMove,localMotion,moveFactor,Real.sq_sqrt hh,mul_pow]

theorem single_choice (hm : BoxSmooth ℓ M) (hr : ∀ y, BoxSmooth ℓ (fun Y ↦ R Y y))
    (ha : ∀ Y, M Y ^ 2 ≤ 1/2) (hb : ∀ Y, ∑ y, R Y y^2 = 1) :
    SmoothChoice ℓ (singleMove M R) := by
  constructor
  · rintro (_|(_|_))
    · exact ((BoxSmooth.const ℓ 1).sub hm.sq).sqrt (fun Y ↦ show 0 < 1-M Y^2 by linarith only [ha Y])
    · exact hm.mul (hr _)
    · exact BoxSmooth.const _ _
  · intro Y
    simp only [single_draw (ha Y)]
    exact (local_ticket (by simpa [moveFactor] using ha Y) (hb Y)).mass

theorem single_price (hl : 0 < ℓ) (hm : BoxSmooth ℓ M)
    (hr : ∀ y, BoxSmooth ℓ (fun Y ↦ R Y y)) (ha : M X^2 ≤ 1/2) (hb : ∑ y, R X y^2 = 1) :
    selectionCost ℓ (singleMove M R) X ≤ 3 * realDir ℓ M X +
      2 * M X^2 * ∑ y, realDir ℓ (fun Y ↦ R Y y) X := by
  unfold selectionCost realDir
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun y a ↦
    (axisD ℓ a (fun Y ↦ R Y y) X)^2),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ ↦ ?_
  have hd := hm.varies hl a X
  have hg := stay_choice_cost (R:=R) (Q:=R) (L:=0) hd (by simpa [moveFactor] using ha)
  have ht : axisD ℓ a (singleMove M R none) X ^ 2 ≤ axisD ℓ a M X ^ 2 := by
    simpa only [moveChoice,singleMove,moveFactor,show (0:ℝ)^2 = 0 by norm_num,
      zero_add,one_mul] using hg
  have he (y) := (hd.times ((hr y).varies hl a X)).value
  rw [Fintype.sum_option,Fintype.sum_sum_type]
  have hh (y) : axisD ℓ a (singleMove M R (some (.inl y))) X =
      axisD ℓ a M X * R X y + M X * axisD ℓ a (fun Y ↦ R Y y) X := he y
  have hz (y) : axisD ℓ a (singleMove M R (some (.inr y))) X = 0 := by
    rw [singleMove,axisD_const]; rfl
  simp only [hh,hz,show (0:ℝ)^2 = 0 by norm_num,sum_const_zero,add_zero]
  linarith only [ht,choice_prod_cost (m:=M X) (d:=axisD ℓ a M X)
    (r':=fun y ↦ axisD ℓ a (fun Y ↦ R Y y) X) hb]

end CoulombBEC
