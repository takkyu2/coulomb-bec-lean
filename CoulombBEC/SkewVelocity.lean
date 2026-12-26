module

public import CoulombBEC.SkewAction
public import CoulombBEC.ResidualBudget

/-!
# Square bound for the skew multiplier on the physical gradient
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def spinScale (t : ℝ) := 2 * stressUnit t * turnBudget

def spinBudget (R P t : ℝ) := 3 * (3 * (spinScale t^2 * (velocityCost R / P^2)))

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem turn_cap (i j : Fin b.N) (a c : Three) (X : Torus b.N) :
    ‖turnField b.side R ε p i j a c X‖ ≤
      turnBudget * energy b.side p * ballKernel b.side R 1 (relativeSite i j X) := by
  by_cases hx : sep b.side i j X ∈ Set.Icc (ε/2) R
  · have hr := (half_pos h.small).trans_le hx.1
    refine (h.turn_estimate hr hx.2 a c).1.trans_eq ?_
    rw [ballKernel,ballPower,← sep,Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr,hx.2⟩)]
    field_simp
  rw [(h.turn_off hx p a c).eq_of_nhds,Pi.zero_apply,norm_zero]
  exact mul_nonneg (mul_nonneg turnBudget_nn (energy_nonneg _ _)) (ballKernel_nn _ _ _ _)

theorem spin_bound (a c : Axis b.N) (X : Torus b.N) :
    ‖spinMatrix b R ε p a c X‖ ≤ (if a.1 = c.1 then 1 else 0:ℝ) *
      (spinScale (energy b.side p) * (incident (ballKernel b.side R 1) c.1 X / b.density)) := by
  by_cases he : a.1 = c.1
  · rw [spinMatrix,ite_eq_left he,ite_eq_left he,he,one_mul,Pi.smul_apply,norm_smul,
      norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg (pairFactor_pos b).le,
      Finset.sum_apply]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun j _ ↦
      h.turn_cap c.1 j a.2 c.2 X)) (mul_nonneg zero_le_two (pairFactor_pos _).le)).trans_eq ?_
    rw [← mul_sum,incident,spinScale,stressUnit,pairFactor]
    ring
  simp [spinMatrix,he]

end SmallBand

namespace WaveFrame
variable {ψ : Amp b.N} (A : WaveFrame b.side ψ)

def spinVelocity (R : ℝ) (p : Wave) (ε : ℝ) : VectorWave b.N :=
  fun a ↦ ∑ c, spinMatrix b R ε p a c * A.D c

theorem spin_power (h : SmallBand b.side R ε p) (X : Torus b.N) :
    vectorPower (A.spinVelocity R p ε) X ≤
      3 * (3 * (spinScale (energy b.side p)^2 * A.speedPower R X)) := by
  let w (c a : Axis b.N) : ℝ := if a.1 = c.1 then 1 else 0
  let u (c : Axis b.N) := spinScale (energy b.side p) *
    (incident (ballKernel b.side R 1) c.1 X / b.density) * ‖A.D c X‖
  have hw (c a) : 0 ≤ w c a := by unfold w; split <;> norm_num
  have ht (a) : ∑ c, w c a ≤ 3 := by
    rw [Fintype.sum_prod_type,sum_eq_single a.1]
    · simp [w]
    · exact fun j _ hj ↦ by simp [w,Ne.symm hj]
    simp
  have hr (c) : ∑ a, w c a ≤ 3 := by
    rw [Fintype.sum_prod_type,sum_eq_single c.1]
    · simp [w]
    · exact fun j _ hj ↦ by simp [w,hj]
    simp
  simp only [vectorPower,spinVelocity,Finset.sum_apply,Pi.mul_apply]
  refine (matrix_square (w:=w) (f:=u) (fun c _ ↦ hw c) (by norm_num) ?_ ht
    (fun c _ ↦ hr c)).trans_eq ?_
  · intro c _ a
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (h.spin_bound a c X) (norm_nonneg _)).trans_eq
      (mul_assoc _ _ _)
  simp only [u,mul_pow,mul_assoc,← mul_sum,speedPower]

theorem spin_cap (h : Ground b ψ) (hl : 1 ≤ b.side) {P : ℝ}
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hs : ShortMode b.side R p) :
    FieldCap b R p A.val (A.spinVelocity R p) (b.N * spinBudget R P (energy b.side p)) := by
  have hi := A.speed_budget h hl hp hd hs.pos (by linarith [hs.strict])
  have hb := ((hi.scale (sq_nonneg (spinScale (energy b.side p)))).scale
    (by norm_num : (0:ℝ) ≤ 3)).scale (by norm_num : (0:ℝ) ≤ 3)
  exact FieldCap.uniform (hb.weaken (le_of_eq (by unfold spinBudget; ring)))
    (Eventually.of_forall fun X _ hε ↦ A.spin_power hε X)

end WaveFrame

end CoulombBEC
