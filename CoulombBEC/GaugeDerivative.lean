module

public import CoulombBEC.RadialGauge

/-!
# Strong convergence of a covariant difference quotient in one coordinate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {F G : FieldFn N}

def phaseSlope (a t : ℝ) := (Complex.exp (Complex.I * ((a*t:ℝ):ℂ)) - 1) / (t:ℂ)

theorem phase_slope_limit (a : ℝ) :
    Tendsto (phaseSlope a) (𝓝[>] 0) (𝓝 (Complex.I * a)) := by
  have hh := ((((hasDerivAt_id' (0:ℝ)).const_mul a).ofReal_comp.const_mul Complex.I).cexp)
  unfold phaseSlope
  simpa only [zero_add,mul_zero,mul_one,Complex.ofReal_zero,Complex.exp_zero,one_mul,
    Complex.real_smul,Complex.ofReal_inv,inv_mul_eq_div] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hh).mono_left (nhdsGT_le_nhdsNE 0)

theorem phase_slope_le (a t : ℝ) : ‖phaseSlope a t‖^2 ≤ a^2 := by
  rw [phaseSlope,norm_div,Complex.norm_real,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,Real.norm_eq_abs,div_pow,sq_abs,sq_abs,← div_pow]
  exact chord_le a t

def slopeError (a x y t : ℝ) := ‖phaseSlope a t * x - Complex.I * y‖^2

theorem slope_limit (a x y : ℝ) :
    Tendsto (slopeError a x y) (𝓝[>] 0) (𝓝 ((a*x-y)^2)) := by
  have he := ((((phase_slope_limit a).mul_const (x:ℂ)).sub_const
    (Complex.I * y)).norm.pow 2)
  unfold slopeError
  simpa only [mul_assoc,← mul_sub,← Complex.ofReal_mul,← Complex.ofReal_sub,
    norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] using he

theorem slope_le (a x y t : ℝ) :
    ‖slopeError a x y t‖ ≤ 2*((a*x)^2+y^2) := by
  rw [Real.norm_eq_abs,slopeError,abs_of_nonneg (sq_nonneg _)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans
    ((sq_sum_bound _ _).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,sq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (phase_slope_le a t) (sq_nonneg _)) le_rfl) zero_le_two

def covDiff (ℓ t : ℝ) (i : Axis N) (F G : FieldFn N) :=
  fun X ↦ F (X + displacement ℓ t i) - F X - Complex.I*t*G X

theorem covDiff_lp (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (ℓ t : ℝ) (i : Axis N) :
    MemLp (covDiff ℓ t i F G) 2 volume :=
  ((translate_norm hF _).sub hF).sub (hG.const_mul _)

theorem covDiff_fourier (hF : RealWave F f) (hG : RealWave G g) (i : Axis N)
    {t : ℝ} (ht : 0 < t) (x : Config N) :
    ‖fc (covDiff ℓ t i F G) x‖^2 / t^2 =
      slopeError (component ℓ x i) (f x) (g x) t := by
  have he : fc (covDiff ℓ t i F G) x =
      (t:ℂ)*(phaseSlope (component ℓ x i) t * f x - Complex.I * g x) := by
    have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    unfold covDiff
    erw [fc_sub ((translate_norm hF.lp (displacement ℓ t i)).sub hF.lp)
      (hG.lp.const_mul _),fc_difference hF.lp,displacement_phase,fc_scalar,
      hF.formula,hG.formula,phaseSlope]
    field_simp
  rw [he,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_div_cancel_left₀ _ (sq_pos_of_pos ht).ne']
  rfl

theorem Domain.momentum_sq (hf : Domain ℓ f) (i : Axis N) :
    Square (momentum ℓ i f) := by
  refine hf.2.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ ?_
  rw [momentum,mul_pow,free_components]
  exact mul_le_mul_of_nonneg_right (single_le_sum
    (fun j _ ↦ sq_nonneg (component ℓ x j)) (mem_univ i)) (sq_nonneg _)

theorem covDiff_limit (hF : RealWave F f) (hG : RealWave G g)
    (hf : Domain ℓ f) (hg : Square g) (i : Axis N) :
    Tendsto (fun t ↦ normSq (covDiff ℓ t i F G) / t^2) (𝓝[>] 0)
      (𝓝 (mass (momentum ℓ i f - g))) := by
  let D := fun (t : ℝ) (x : Config N) ↦ slopeError (component ℓ x i) (f x) (g x) t
  let l := fun x ↦ ((momentum ℓ i f - g) x)^2
  have hd : Tendsto (fun t ↦ ∑' x, D t x) (𝓝[>] 0) (𝓝 (∑' x, l x)) := by
    refine tendsto_tsum_of_dominated_convergence
      ((Summable.add (hf.momentum_sq i) hg).mul_left 2) (fun x ↦ slope_limit _ _ _) ?_
    exact Eventually.of_forall fun t x ↦ slope_le _ _ _ _
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs := (fourier_mass (covDiff_lp hF.lp hG.lp ℓ t i)).div_const (t^2)
  exact (hs.congr_fun (fun x ↦ (covDiff_fourier hF hG i (show 0 < t from ht) x).symm)).tsum_eq

end CoulombBEC
