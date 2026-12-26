module

public import CoulombBEC.Splitting
public import CoulombBEC.Connected

/-!
# Hyperbolic truncation of a ground-state amplitude
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open Real

def radialLift (x : ℝ) := √(1+x^2)

theorem radialLift_sq (x : ℝ) : radialLift x ^ 2 = 1+x^2 :=
  sq_sqrt (by positivity)

theorem radialLift_pos (x : ℝ) : 0 < radialLift x := by unfold radialLift; positivity

/-- The plane curve has unit speed, including at zero. -/
theorem hyperbolic_contraction (x y : ℝ) :
    (radialLift x - radialLift y)^2 + (arsinh x - arsinh y)^2 ≤ (x-y)^2 := by
  let f (r : ℝ) : ℂ := ↑(radialLift r) + ↑(arsinh r) * Complex.I
  let v (r : ℝ) : ℂ := ↑(r / radialLift r) + ↑((radialLift r)⁻¹) * Complex.I
  have hd (r : ℝ) : HasDerivAt f (v r) r := by
    have h : HasDerivAt radialLift (r / radialLift r) r := by
      convert (((hasDerivAt_id' r).pow 2).const_add (1:ℝ)).sqrt (by change 1 + r^2 ≠ (0:ℝ); positivity) using 1
      · rfl
      · simp [radialLift]
        ring
    exact h.ofReal_comp.add ((hasDerivAt_arsinh r).ofReal_comp.mul_const _)
  have hv (r : ℝ) : ‖v r‖ ≤ 1 := by
    rw [show v r = _ from rfl,Complex.norm_add_mul_I, div_pow, inv_pow, radialLift_sq,
      ← one_div, ← add_div, add_comm (r^2), div_self (by positivity),sqrt_one]
  have hc := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ ↦ (hd r).hasDerivWithinAt) (fun r _ ↦ hv r) (Set.mem_univ y) (Set.mem_univ x)
  have hk := pow_le_pow_left₀ (norm_nonneg _) hc 2
  simpa [f,complex_sq_re_im] using hk

theorem hyperbolic_l2 {N : ℕ} {f : Torus N → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x ↦ radialLift (f x)) 2 volume ∧ MemLp (fun x ↦ arsinh (f x)) 2 volume := by
  have hv (x : ℝ) := hyperbolic_contraction x 0
  simp only [radialLift, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,zero_pow,add_zero,
    sqrt_one,arsinh_zero,sub_zero] at hv
  have hc : Continuous radialLift := by unfold radialLift; fun_prop
  refine ⟨(hf.norm.add (memLp_const (1:ℝ))).mono
    (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_),
    hf.mono (continuous_arsinh.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)⟩
  · simp only [Pi.add_apply, Real.norm_eq_abs,abs_of_pos (radialLift_pos _),
      abs_of_nonneg (show 0 ≤ |f x| + 1 by positivity)]
    nlinarith [radialLift_sq (f x),radialLift_pos (f x),sq_abs (f x),abs_nonneg (f x)]
  · simp only [Real.norm_eq_abs]
    nlinarith [hv (f x),sq_nonneg (√(1+f x ^ 2) - 1),sq_abs (f x),sq_abs (arsinh (f x)),
      abs_nonneg (f x),abs_nonneg (arsinh (f x))]

variable {b : Box} {E : ℝ} {f : Torus b.N → ℝ}

theorem Bottom.log_cost (h : Bottom b E) (hf : PositionMin b E (liftR f)) :
    FiniteEnergy b.side (liftR (fun x ↦ arsinh (f x))) ∧
    positionKinetic b.side (liftR (fun x ↦ arsinh (f x))) ≤ -E := by
  let G := liftR (fun x ↦ radialLift (f x))
  let H := liftR (fun x ↦ arsinh (f x))
  have hl : MemLp f 2 volume := by simpa [liftR] using hf.1.1.re
  obtain ⟨hg,hh⟩ := hyperbolic_l2 hl
  have hc (x y) : ‖G x - G y‖ ^ 2 + ‖H x - H y‖ ^ 2 ≤ ‖liftR f x - liftR f y‖ ^ 2 := by
    simpa [G,H,liftR,← Complex.ofReal_sub] using hyperbolic_contraction (f x) (f y)
  obtain ⟨hG,hH,hk⟩ := contraction (G := G) (H := H) hf.1 hg.ofReal hh.ofReal hc
  have ha (x) : ‖G x‖ ^ 2 = ‖liftR f x‖ ^ 2 + 1 := by simp [G,radialLift_sq,add_comm]
  have hm : normSq G = normSq (liftR f) + 1 := by
    simp only [normSq,ha]
    rw [integral_add (normSq_int hf.1.1) (integrable_const _)]
    simp
  have he := h.position hG
  rw [hm,positionForm,potential_const b.side_pos hG hf.1 1 ha] at he
  have he' := hf.2
  unfold positionForm at he'
  exact ⟨hH,by linarith⟩

end CoulombBEC
