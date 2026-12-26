module

public import CoulombBEC.RadialTransform

/-!
# Uniform and Lipschitz estimates for the Coulomb transform, including the centre
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set
open scoped ContDiff

structure CoreRegular (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

structure FlatCore (f : ℝ → ℝ) : Prop extends CoreRegular f where
  flat : f =ᶠ[𝓝 0] fun _ ↦ 1

variable {f g : ℝ → ℝ}

theorem AwayJet.core (hf : AwayJet f) : CoreRegular f := ⟨hf.smooth,hf.compact⟩

theorem CoreRegular.next (hf : CoreRegular f) : CoreRegular (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.smooth).2,hf.compact.deriv⟩

theorem CoreRegular.diff (hf : CoreRegular f) (r : ℝ) : HasDerivAt f (deriv f r) r :=
  ((contDiff_infty_iff_deriv.mp hf.smooth).1 r).hasDerivAt

theorem FlatCore.away (hf : FlatCore f) : AwayJet (deriv f) :=
  ⟨hf.next.smooth,by simpa using hf.flat.deriv,hf.compact.deriv⟩

theorem FlatCore.subtract (hf : FlatCore f) (hg : FlatCore g) : AwayJet (f-g) :=
  ⟨hf.smooth.sub hg.smooth,by
    filter_upwards [hf.flat,hg.flat] with x h k
    simp [h,k],hf.compact.sub hg.compact⟩

theorem CoreRegular.integrable (hf : CoreRegular f) :
    Integrable (fun x : Space ↦ radQuot f ‖x‖) volume := by
  rw [integrable_fun_norm_addHaar volume (f := radQuot f)]
  simp only [finrank_euclideanSpace,Fintype.card_fin,Nat.reduceSub,smul_eq_mul]
  have hi : Integrable (fun r ↦ r * f r) volume :=
    (continuous_id.mul hf.smooth.continuous).integrable_of_hasCompactSupport
      (hf.compact.mul_left (f := id))
  refine hi.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro r hr
  change r * f r = r^2 * radQuot f r
  have hr' : 0 < r := hr
  unfold radQuot
  field_simp

theorem CoreRegular.modulated (hf : CoreRegular f) (k : Space) :
    Integrable (fun x : Space ↦ cos (inner ℝ x k) * radQuot f ‖x‖) volume :=
  hf.integrable.bdd_mul (by fun_prop)
    (c := 1) (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem CoreRegular.transform_sub (hf : CoreRegular f) (hg : CoreRegular g) (k : Space) :
    radTransform (f-g) k = radTransform f k - radTransform g k := by
  simp only [radTransform,radQuot,Pi.sub_apply,sub_div,mul_sub]
  exact integral_sub (hf.modulated k) (hg.modulated k)

def coreMass (f : ℝ → ℝ) := ∫ x : Space, |radQuot f ‖x‖|
def coreSlope (f : ℝ → ℝ) := ∫ x : Space, |f ‖x‖|

theorem CoreRegular.bound (hf : CoreRegular f) (k : Space) :
    |radTransform f k| ≤ coreMass f := by
  rw [radTransform,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hf.integrable.abs
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)

theorem CoreRegular.test (hf : CoreRegular f) : CompactTest (fun x ↦ f ‖x‖) := by
  refine ⟨hf.smooth.continuous.comp continuous_norm,?_⟩
  have ht := hf.compact
  rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact] at ht ⊢
  exact ht.comp_tendsto (tendsto_norm_cocompact_atTop.mono_right atTop_le_cocompact)

theorem CoreRegular.lipschitz (hf : CoreRegular f) (k l : Space) :
    |radTransform f k - radTransform f l| ≤ coreSlope f * ‖k-l‖ := by
  rw [radTransform,radTransform,← integral_sub (hf.modulated k) (hf.modulated l),
    ← Real.norm_eq_abs,coreSlope,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hf.test.integrable.abs.mul_const _)
  filter_upwards with x
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,radQuot,abs_div,abs_norm]
  have ht := abs_cos_sub_cos_le (inner ℝ x k) (inner ℝ x l)
  rw [← inner_sub_right] at ht
  apply (mul_le_mul_of_nonneg_right (ht.trans (abs_real_inner_le_norm _ _)) (by positivity)).trans
  by_cases hx : x = 0
  · simp [hx]; positivity
  have hp := norm_pos_iff.mpr hx
  field_simp
  exact le_rfl

theorem CoreRegular.continuous (hf : CoreRegular f) : Continuous (radTransform f) := by
  apply LipschitzWith.continuous (K := ⟨coreSlope f,integral_nonneg fun _ ↦ abs_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro k l
  rw [Real.dist_eq,dist_eq_norm]
  exact hf.lipschitz k l

end CoulombBEC
