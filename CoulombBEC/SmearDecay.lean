module

public import CoulombBEC.RadialCoefficient
public import CoulombBEC.CoreDecay

/-!
# Rapid decay of the cloud transform, including the linear term at the origin
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped ContDiff

def cloudRoot := deriv (deriv smearProfile)
def cloudTail (m : ℕ) := 1 + coreMass (evenProfile m cloudRoot) / (4*π)

theorem cloudTail_pos (m : ℕ) : 0 < cloudTail m := by
  unfold cloudTail coreMass
  positivity

theorem cloudRoot_regular : CoreRegular cloudRoot := smear_regular.next.next

theorem cloudRoot_linear : cloudRoot =ᶠ[𝓝 0] fun x ↦ (1/smearMass)*x^1 := by
  let a := -outerMoment 1 0 / smearMass
  let c := 1/(6*smearMass)
  have h₁ : deriv (fun r : ℝ ↦ 1+a*r+c*r^3) = fun r ↦ a+3*c*r^2 := by
    funext r
    have he := (((hasDerivAt_id' r).const_mul a).const_add 1).add
      (((hasDerivAt_id' r).pow 3).const_mul c)
    exact he.deriv.trans (by norm_num; ring)
  have h₂ : deriv (fun r : ℝ ↦ a+3*c*r^2) = fun r ↦ (1/smearMass)*r^1 := by
    funext r
    have he := (((hasDerivAt_id' r).pow 2).const_mul (3*c)).const_add a
    refine he.deriv.trans ?_
    norm_num
    unfold c
    ring
  rw [← h₂,← h₁]
  exact smear_flat.deriv.deriv

theorem cloudRoot_away : AwayJet (deriv (deriv cloudRoot)) := by
  have h : deriv (fun x : ℝ ↦ (1/smearMass)*x^1) = fun _ ↦ 1/smearMass := by
    simp
  refine ⟨cloudRoot_regular.next.next.smooth,?_,cloudRoot_regular.next.next.compact⟩
  simpa only [h,deriv_const'] using cloudRoot_linear.deriv.deriv

theorem cloudTail_regular (m : ℕ) : CoreRegular (evenProfile m cloudRoot) := by
  induction m with
  | zero => exact cloudRoot_regular
  | succ m ih => exact ih.next.next

theorem cloudRoot_power (m : ℕ) (k : Space) :
    radTransform (evenProfile m cloudRoot) k = (-‖k‖^2)^m * radTransform cloudRoot k := by
  cases m
  · simp [evenProfile]
  next m =>
    have he : evenProfile (m+1) cloudRoot = evenProfile m (deriv (deriv cloudRoot)) := by
      induction m with
      | zero => rfl
      | succ m ih => exact congrArg (fun f : ℝ → ℝ ↦ deriv (deriv f)) ih
    have hx := cloudRoot_regular.power_defect (by decide : 1 ≠ 0) cloudRoot_linear k
    rw [coreDefect] at hx
    rw [he,cloudRoot_away.iterate,pow_succ _ m,mul_assoc]
    exact congrArg (_ * ·) (by linarith only [hx])

theorem smearSymbol_decay {ℓ R : ℝ} (hr : 0 < R) (m : ℕ) (p : Wave) :
    (R*radius ℓ p)^(2*m) * |smearSymbol ℓ R p| ≤ cloudTail m := by
  let k := R • point (mesh ℓ) p
  have he := congrArg abs (cloudRoot_power m k)
  rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg (sq_nonneg ‖k‖),← pow_mul] at he
  have hk : ‖k‖ = R*radius ℓ p := by
    unfold k
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rfl
  rw [smearSymbol,smearAt,smear_regular.stretch_laplace hr,abs_div,
    abs_of_pos (by positivity : 0 < 4*π),← mul_div_assoc,← hk]
  change ‖k‖^(2*m) * |radTransform cloudRoot k| / (4*π) ≤ _
  rw [← he]
  exact (div_le_div_of_nonneg_right ((cloudTail_regular m).bound k)
    (by positivity : 0 ≤ 4*π)).trans (le_add_of_nonneg_left zero_le_one)

end CoulombBEC
