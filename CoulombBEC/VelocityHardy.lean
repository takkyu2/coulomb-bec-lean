module

public import CoulombBEC.LogWeight
public import CoulombBEC.HessianRate

/-!
# Apply the local Hardy estimate separately to every velocity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {A : FieldFn b.N} {D : Axis b.N → FieldFn b.N}
  {R r : ℝ}

theorem Ground.log_diagonal (h : Ground b ψ) (ha : RealWave A ψ)
    (hf : ∀ j, RealWave (D j) (momentum b.side j ψ)) :
    ∑ j, normSq (fun X ↦ D j X / A X * D j X) ≤
      2 * (hessianCost b ψ + fourthKinetic b ψ) := by
  refine le_trans ?_ (h.log_fourth ha hf).2
  exact sum_le_sum fun j _ ↦ single_le_sum (f := fun a ↦
    normSq (fun X ↦ D (j.1,a) X / A X * D j X))
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (mem_univ j.2)

theorem Ground.crossed_gradient (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ha : RealWave A ψ)
    (hf : ∀ j, RealWave (D j) (momentum b.side j ψ)) (hR : 0 < R)
    (hs : R < b.side/2) (hr : 0 < r) :
    let g := ballKernel b.side R 1
    (∀ j : Axis b.N, Integrable (fun X ↦ crossed g j.1 X * ‖D j X‖^2) volume) ∧
    2 * (∑ j : Axis b.N, expect (D j) (crossed g j.1)) ≤
      (b.N * 3 : ℝ) * (b.density^4 * crossedCost b.density R / r^2) +
      r^2 * (2*(hessianCost b ψ + fourthKinetic b ψ)) := by
  have he (j : Axis b.N) := h.crossed_ball hl hd ha hR hs j.1
  have hi (j : Axis b.N) :=
    gradient_weight_from_law ha.lp (h.nonvanishing ha) (hf j).lp ((h.log_fourth ha hf).1 j j)
      (crossed_meas (ballKernel_meas _ _ _) (i := j.1)) (crossed_nn (ballKernel_nn _ _ _))
      (he j).1 hr
  refine ⟨fun j ↦ (hi j).1,?_⟩
  rw [mul_sum]
  have hu := sum_le_sum (s := univ) fun j _ ↦ (hi j).2
  rw [sum_add_distrib,← mul_sum _ _ (r^2)] at hu
  refine hu.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left (h.log_diagonal ha hf)
    (sq_nonneg _)))
  have hx (j : Axis b.N) := (he j).2
  simp only [positionLaw_integral ha] at hx
  refine le_trans (sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right (hx j) (sq_nonneg r)) ?_
  simp [nsmul_eq_mul,Axis]

theorem Ground.hardy_velocity (h : Ground b ψ) (hR : 0 < R)
    (hs : R < b.side/2) (hf : ∀ j, RealWave (D j) (momentum b.side j ψ))
    (hc : ∀ j : Axis b.N, Integrable (fun X ↦
      crossed (ballKernel b.side R 1) j.1 X * ‖D j X‖^2) volume) :
    let g := ballKernel b.side R 1
    (∀ j : Axis b.N, Integrable (fun X ↦ incident g j.1 X^2 * ‖D j X‖^2) volume) ∧
    (∑ j : Axis b.N, expect (D j) (fun X ↦ incident g j.1 X^2)) ≤
      4 * fourthKinetic b ψ + 12/R^2*kinetic b.side ψ +
      14*(∑ j : Axis b.N, expect (D j) (crossed g j.1)) := by
  obtain ⟨J,hj⟩ := h.eigen.regular.second_fields
  have hh (j : Axis b.N) := hardy_incident (P := fun a ↦ J j (j.1,a))
    b.side_pos hR hs (fun a ↦ (hf j).derivative (hj j (j.1,a))) (hc j)
  refine ⟨fun j ↦ (hh j).1,?_⟩
  refine (sum_le_sum (s := univ) fun j _ ↦ (hh j).2).trans_eq ?_
  simp only [sum_add_distrib,← mul_sum,(hj _ _).mass_eq,(hf _).mass_eq,
    (h.eigen.regular.momentum _).partial_mass,(regular_fourth h.eigen.regular).2,
    mass_momentum h.eigen.regular]

end CoulombBEC
