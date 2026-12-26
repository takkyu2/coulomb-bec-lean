module

public import CoulombBEC.Strong

/-!
# Bounded multipliers and translated difference quotients
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

structure ShiftLine (N : ℕ) where
  shift : ℝ → Torus N
  freq : Config N → ℝ
  phase : ∀ x t, character x (shift t) =
    Complex.exp (Complex.I * ((freq x * t:ℝ):ℂ))

def slopeAmp {N : ℕ} (L : ShiftLine N) (f : Amp N) : Amp N := fun x ↦ L.freq x * f x

variable {N : ℕ} {L : ShiftLine N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}

theorem Strong.fixed (hf : MemLp F 2 volume) : Strong (fun _ ↦ F) F :=
  ⟨fun _ ↦ hf,hf,tendsto_const_nhds⟩

theorem strong_translate (hf : MemLp F 2 volume) (L : ShiftLine N) :
    Strong (fun t X ↦ F (X + L.shift t)) F := by
  refine Strong.from_sq (fun _ ↦ translate_norm hf _) hf ?_
  let D := fun (t : ℝ) (x : Config N) ↦
    ‖(character x (L.shift t) - 1) * fc F x‖^2
  have ht : Tendsto (fun t ↦ ∑' x, D t x) (𝓝[>] 0) (𝓝 (∑' _ : Config N, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence ((fourier_mass hf).summable.mul_left 4)
      (fun x ↦ ?_) (Eventually.of_forall fun t x ↦ ?_)
    · simp only [D,L.phase]
      have hj : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ((((((hj.const_mul (L.freq x)).ofReal).const_mul Complex.I).cexp.sub_const
        1).mul_const (fc F x)).norm.pow 2)
    · have he : ‖character x (L.shift t) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by simp [character_norm]; norm_num)
      dsimp only [D]
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) he 2).trans (by norm_num)) (sq_nonneg _)
  rw [tsum_zero] at ht
  refine ht.congr' (Eventually.of_forall fun t ↦ ?_)
  have hm := fourier_mass ((translate_norm hf (L.shift t)).sub hf)
  exact (hm.congr_fun fun x ↦ by simp only [D,← fc_difference hf]; rfl).tsum_eq

def stepQuot (L : ShiftLine N) (F : FieldFn N) (t : ℝ) : FieldFn N :=
  fun X ↦ (Complex.I * (t:ℂ))⁻¹ * (F (X + L.shift t) - F X)

theorem Strong.step {f : Amp N} (ha : RealWave F f) (hb : RealWave G (slopeAmp L f)) :
    Strong (stepQuot L F) G := by
  have hi (t) : MemLp (stepQuot L F t) 2 volume :=
    ((translate_norm ha.lp _).sub ha.lp).const_mul _
  refine from_sq hi hb.lp ?_
  let D := fun t x ↦ slopeError (L.freq x) (f x) (slopeAmp L f x) t
  have ht : Tendsto (fun t ↦ ∑' x, D t x) (𝓝[>] 0) (𝓝 (∑' _ : Config N, (0:ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence ((Summable.add hb.square hb.square).mul_left 2)
      (fun x ↦ ?_) (Eventually.of_forall fun t x ↦ slope_le _ _ _ _)
    simpa [D,slopeAmp] using slope_limit (L.freq x) (f x) (slopeAmp L f x)
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'
  have hh := fourier_mass ((hi t).sub hb.lp)
  refine (hh.congr_fun fun x ↦ ?_).tsum_eq
  symm
  change ‖fc (fun X ↦ stepQuot L F t X - G X) x‖^2 = D t x
  rw [fc_sub (hi t) hb.lp]
  unfold stepQuot
  rw [fc_scalar,fc_difference ha.lp,L.phase,ha.formula,hb.formula]
  dsimp only [D,slopeError,phaseSlope]
  have hn (a b : ℂ) : ‖(Complex.I * (t:ℂ))⁻¹*a - b‖ = ‖a/(t:ℂ)-Complex.I*b‖ := by
    rw [← one_mul ‖_‖,← Complex.norm_I,← norm_mul]
    congr 1
    field_simp
  rw [hn,div_mul_eq_mul_div]

end CoulombBEC
