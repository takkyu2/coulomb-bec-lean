module

public import CoulombBEC.ShortExponent

/-!
# Strong differentiation of the free heat evolution on its full graph domain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ s : ℝ} {f : Amp N} {F G : FieldFn N} {H : ℝ → FieldFn N}

theorem damp_le (hs : 0 ≤ s) (ℓ : ℝ) (k : Config N) :
    |dampCoeff ℓ s k| ≤ 1 := by
  rw [dampCoeff,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (free_nonneg ..)

theorem heat_exists (ℓ : ℝ) (hs : 0 ≤ s) (h : MemLp F 2 volume) :
    ∃ G, HeatPair ℓ s F G := by
  let u := fun k ↦ (dampCoeff ℓ s k:ℂ)*fc F k
  have hh : Summable (fun k ↦ ‖u k‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (fourier_mass h).summable
    apply pow_le_pow_left₀ (norm_nonneg _)
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (damp_le hs ..)
  obtain ⟨G,hg,he⟩ := fourier_exists hh
  exact ⟨G,h,hg,fun k ↦ congrFun he k⟩

def heatQuot (F : FieldFn N) (H : ℝ → FieldFn N) (s : ℝ) : FieldFn N :=
  fun X ↦ ((shortTime s:ℂ))⁻¹ * (F X - H s X)

theorem heatQuot_mode (h : ∀ t, HeatPair ℓ (shortTime t) F (H t))
    (hf : RealWave F f) (s : ℝ) (k : Config N) :
    fc (heatQuot F H s) k = ((-expSlope (shortTime s) (-free ℓ k)*f k:ℝ):ℂ) := by
  unfold heatQuot
  rw [fc_scalar,fc_sub hf.lp (h s).finish,(h s).modes,hf.formula,
    dampCoeff,expSlope,show shortTime s * -free ℓ k = -shortTime s * free ℓ k by ring]
  push_cast
  ring

theorem heatQuot_strong (h : ∀ t, HeatPair ℓ (shortTime t) F (H t))
    (hf : RealWave F f) (hg : RealWave G (lap ℓ f)) :
    Strong (heatQuot F H) G := by
  have hi (s) : MemLp (heatQuot F H s) 2 volume := (hf.lp.sub (h s).finish).const_mul _
  refine Strong.from_sq hi hg.lp ?_
  let D := fun t k ↦ (-expSlope t (-free ℓ k)*f k - lap ℓ f k)^2
  have ht : Tendsto (fun t ↦ ∑' k, D t k) (𝓝[>] 0) (𝓝 (∑' _ : Config N, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (hg.square.mul_left 4) (fun k ↦ ?_) ?_
    · simpa [D,lap] using ((((expSlope_limit (-free ℓ k)).neg.mul_const (f k)).sub_const
        (lap ℓ f k)).pow 2)
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with t hp ht k
    have hb := expSlope_bound (neg_nonpos.mpr (free_nonneg ℓ k)) (le_of_lt hp) ht.le
    simp only [abs_zero,Real.exp_zero,one_mul,abs_neg] at hb
    have hh : |-expSlope t (-free ℓ k)*f k| ≤ |lap ℓ f k| := by
      rw [abs_mul,abs_neg,lap,abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    dsimp only [D]
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub ..).trans (add_le_add hh le_rfl)) 2).trans_eq ?_
    rw [← two_mul,mul_pow,sq_abs]; ring
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [shortTime_eq] with t ht'
  have hh := fourier_mass ((hi t).sub hg.lp)
  refine (hh.congr_fun fun k ↦ ?_).tsum_eq
  change D t k = ‖fc (fun X ↦ heatQuot F H t X - G X) k‖^2
  rw [fc_sub (hi t) hg.lp,heatQuot_mode h hf,hg.formula,ht',← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

end CoulombBEC
