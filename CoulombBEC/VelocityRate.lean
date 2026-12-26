module

public import CoulombBEC.VelocityHardy

/-!
# All-box velocity-weighted incidence, with a vanishing high-density bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {D : Axis b.N → FieldFn b.N} {R P : ℝ}

def rawVelocityCost (R : ℝ) :=
  18 * hessianConstant + 3 * staticConstant / R^2 + 21 * crossedCost 1 R

theorem rawVelocityCost_pos (R : ℝ) : 0 < rawVelocityCost R := by
  have := hessianConstant_pos
  have := staticConstant_pos
  have := fiveMarginal_nn
  unfold rawVelocityCost crossedCost
  positivity

theorem crossedCost_le (hd : 1 ≤ b.density) (hR : 0 < R) :
    crossedCost b.density R ≤ crossedCost 1 R := by
  unfold crossedCost
  have := b.density_pos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add (div_le_div_of_nonneg_left (by positivity) one_pos hd) le_rfl) _) fiveMarginal_nn

theorem velocity_remainder (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hR : 0 < R) :
    4 * fourthKinetic b ψ + 12/R^2*kinetic b.side ψ +
      7 * ((b.N * 3 : ℝ) * (b.density^4 * crossedCost b.density R / (b.density*P)^2) +
        (b.density*P)^2 * (2*(hessianCost b ψ + fourthKinetic b ψ))) ≤
       b.density^2 * (b.N * rawVelocityCost R / P^2) := by
  have hh := uniform_hessian h hl hp hd
  have hx := zero_lt_one.trans_le hp
  have hn := b.num_pos
  have hv := b.vol_pos
  have hy := b.density_pos
  have hs := staticConstant_pos
  have hc := hessianConstant_pos
  have h1 : 1 ≤ b.density := (one_le_pow₀ hp).trans hd
  have h2 : P^2 ≤ b.density^2 := pow_le_pow_left₀ hx.le
    ((le_self_pow₀ hp (by decide : 7 ≠ 0)).trans hd) _
  let n := b.density^2 * b.N / P^2
  have he : (b.N:ℝ) ≤ n := by
    rw [le_div_iff₀ (by positivity : 0 < P^2),mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hn.le
  have ht : kinetic b.side ψ ≤ n*(staticConstant/4) := by
    refine (uniform_kinetic h h1).trans (mul_le_mul_of_nonneg_right (le_trans ?_ he)
      (by positivity))
    rw [b.number]
    exact le_mul_of_one_le_left hv.le h1
  have hq : fourthKinetic b ψ ≤ hessianConstant*n := by
    refine (le_add_of_nonneg_left (hessian_bounds h).1).trans (hh.trans ?_)
    exact (div_le_self (by positivity) (one_le_pow₀ hp)).trans
      (mul_le_mul_of_nonneg_left he hc.le)
  have hw : (b.density*P)^2 * (2*(hessianCost b ψ + fourthKinetic b ψ)) ≤
      2*hessianConstant*n := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh zero_le_two)
      (sq_nonneg _)).trans_eq ?_
    unfold n
    field_simp
  have hz : (b.N*3:ℝ) * (b.density^4 * crossedCost b.density R / (b.density*P)^2) ≤
      3 * n * crossedCost 1 R := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (crossedCost_le h1 hR)
      (by unfold n; positivity : 0 ≤ 3*n))
    unfold n
    field_simp
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 12/R^2))) (mul_le_mul_of_nonneg_left
    (add_le_add hz hw) (by norm_num : (0:ℝ) ≤ 7))).trans_eq ?_
  unfold n rawVelocityCost
  ring

theorem Ground.raw_velocity_incident (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hR : 0 < R) (hs : R < b.side/2)
    (hf : ∀ j, RealWave (D j) (momentum b.side j ψ)) :
    let g := ballKernel b.side R 1
    (∀ j : Axis b.N, Integrable (fun X ↦ (incident g j.1 X / b.density)^2 * ‖D j X‖^2) volume) ∧
    (∑ j : Axis b.N, expect (D j) (fun X ↦ (incident g j.1 X / b.density)^2)) ≤
      b.N * rawVelocityCost R / P^2 := by
  obtain ⟨A,ha⟩ := h.1.real_wave
  have hx := b.density_pos
  have hv := zero_lt_one.trans_le hp
  have h1 : 1 ≤ b.density := (one_le_pow₀ hp).trans hd
  obtain ⟨hi,he⟩ := h.crossed_gradient hl h1 ha hf hR hs
    (show 0 < b.density*P by positivity)
  obtain ⟨hj,hk⟩ := h.hardy_velocity hR hs hf hi
  have hu := velocity_remainder h hl hp hd hR
  dsimp only [expect]
  simp only [div_pow,div_mul_eq_mul_div,integral_div,← sum_div]
  refine ⟨fun j ↦ (hj j).div_const _,?_⟩
  rw [div_le_iff₀ (sq_pos_of_pos hx),mul_comm _ (b.density^2)]
  unfold expect at he hk
  linarith only [he,hk,hu]

/-- Enlarge tiny balls to radius 1/8 before applying the localized Hardy estimate. -/
def velocityCost (R : ℝ) :=
  18 * hessianConstant + 3 * staticConstant / (1/8)^2 + 21 * crossedCost 1 (R+1/8)

theorem velocityCost_pos (R : ℝ) : 0 < velocityCost R := by
  have := hessianConstant_pos
  have := staticConstant_pos
  have := fiveMarginal_nn
  unfold velocityCost crossedCost
  positivity

theorem raw_velocity_le (hR : 0 < R) :
    rawVelocityCost (max R (1/8)) ≤ velocityCost R := by
  have h₁ : 0 < (1:ℝ)/8 := by norm_num
  have h₂ := le_max_right R ((1:ℝ)/8)
  have h₃ : max R (1/8) ≤ R+1/8 := max_le (by linarith) (by linarith)
  have := staticConstant_pos
  have := fiveMarginal_nn
  unfold rawVelocityCost velocityCost crossedCost
  gcongr

theorem enlarge_kernel {L : ℝ} (h : R ≤ L) (ℓ : ℝ) (k : ℕ) (z : Site) :
    ballKernel ℓ R k z ≤ ballKernel ℓ L k z := by
  by_cases hx : siteRadius ℓ z ∈ Set.Ioc (0:ℝ) R
  · have hy : siteRadius ℓ z ∈ Set.Ioc (0:ℝ) L := ⟨hx.1,hx.2.trans h⟩
    simp only [ballKernel,ballPower,Set.indicator_of_mem hx,Set.indicator_of_mem hy,le_refl]
  rw [ballKernel,ballPower,Set.indicator_of_notMem hx]
  exact ballKernel_nn ..

theorem Ground.velocity_incident (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hR : 0 < R) (hs : R < b.side/2)
    (hf : ∀ j, RealWave (D j) (momentum b.side j ψ)) :
    let g := ballKernel b.side R 1
    (∀ j : Axis b.N, Integrable (fun X ↦ (incident g j.1 X / b.density)^2 * ‖D j X‖^2) volume) ∧
    (∑ j : Axis b.N, expect (D j) (fun X ↦ (incident g j.1 X / b.density)^2)) ≤
      b.N * velocityCost R / P^2 := by
  let L := max R (1/8)
  have hl' : 0 < L := lt_of_lt_of_le hR (le_max_left ..)
  have hs' : L < b.side/2 := max_lt hs (by linarith)
  obtain ⟨hi,_⟩ := h.raw_velocity_incident hl hp hd hR hs hf
  obtain ⟨hj,he⟩ := h.raw_velocity_incident hl hp hd hl' hs' hf
  refine ⟨hi,le_trans ?_ (he.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (raw_velocity_le hR) b.num_pos.le) (sq_nonneg P)))⟩
  refine sum_le_sum fun j _ ↦ integral_mono (hi j) (hj j) fun X ↦ ?_
  have hx : 0 ≤ incident (ballKernel b.side R 1) j.1 X :=
    sum_nonneg fun _ _ ↦ ballKernel_nn ..
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hx b.density_pos.le)
    (div_le_div_of_nonneg_right (sum_le_sum fun _ _ ↦ enlarge_kernel (le_max_left ..) _ _ _)
      b.density_pos.le) _) (sq_nonneg _)

end CoulombBEC
