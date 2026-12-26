module

public import CoulombBEC.CoreCharge

/-!
# The point defect is insensitive to regular radial powers vanishing at the origin
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set
open scoped ContDiff
variable {f g : ℝ → ℝ} {R c : ℝ}

theorem CoreRegular.sub (hf : CoreRegular f) (hg : CoreRegular g) :
    CoreRegular (f-g) := ⟨hf.smooth.sub hg.smooth,hf.compact.sub hg.compact⟩

theorem CoreRegular.defect_sub (hf : CoreRegular f) (hg : CoreRegular g) (k : Space) :
    coreDefect (f-g) k = coreDefect f k - coreDefect g k := by
  rw [coreDefect,hf.deriv_sub hg,hf.next.deriv_sub hg.next,
    hf.next.next.transform_sub hg.next.next,hf.transform_sub hg]
  unfold coreDefect
  ring

theorem CoreRegular.scalar (hf : CoreRegular f) (c : ℝ) :
    CoreRegular (fun r ↦ c * f r) :=
  ⟨contDiff_const.mul hf.smooth,hf.compact.mul_left (f:=fun _ ↦ c)⟩

theorem CoreRegular.deriv_scalar (hf : CoreRegular f) (c : ℝ) :
    deriv (fun r ↦ c * f r) = fun r ↦ c * deriv f r :=
  funext fun r ↦ ((hf.diff r).const_mul c).deriv

theorem transform_scalar (f : ℝ → ℝ) (c : ℝ) (k : Space) :
    radTransform (fun r ↦ c * f r) k = c * radTransform f k := by
  simp only [radTransform,radQuot,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem CoreRegular.defect_scalar (hf : CoreRegular f) (c : ℝ) (k : Space) :
    coreDefect (fun r ↦ c * f r) k = c * coreDefect f k := by
  rw [coreDefect,hf.deriv_scalar,hf.next.deriv_scalar,transform_scalar,transform_scalar]
  unfold coreDefect
  ring

theorem CoreRegular.dilate (hf : CoreRegular f) (hR : 0 < R) :
    CoreRegular (stretchProfile R f) :=
  ⟨hf.smooth.comp (contDiff_const.mul contDiff_id),
    hf.compact.comp_homeomorph (Homeomorph.mulLeft₀ R⁻¹ (by positivity))⟩

theorem CoreRegular.defect_dilate (hf : CoreRegular f) (hR : 0 < R) (k : Space) :
    coreDefect (stretchProfile R f) k = coreDefect f (R • k) := by
  rw [coreDefect,coreDefect,hf.stretch_laplace hR,stretch_transform hR,norm_smul,
    norm_of_nonneg hR.le]
  ring

theorem CoreRegular.defect_zero (hf : CoreRegular f) {m : ℕ} (hm : m ≠ 0)
    (he : ∀ r : ℝ, 0 < r → ∀ k, coreDefect f k = r^m * coreDefect f (r • k))
    (k : Space) : coreDefect f k = 0 := by
  have hc : Continuous (coreDefect f) :=
    hf.next.next.continuous.add ((continuous_norm.pow 2).mul hf.continuous)
  have hd : Continuous (fun t : ℝ ↦ t^m * coreDefect f (t • k)) :=
    (continuous_id.pow _).mul (hc.comp (continuous_id.smul continuous_const))
  have ht : Tendsto (fun _ : ℝ ↦ coreDefect f k) (𝓝[>] 0) (𝓝 0) := by
    have ha := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simp only [zero_pow hm,zero_mul] at ha
    exact ha.congr' (Eventually.mono self_mem_nhdsWithin fun r hr ↦ (he r hr k).symm)
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem CoreRegular.power_defect (hf : CoreRegular f) {m : ℕ} (hm : m ≠ 0)
    (he : f =ᶠ[𝓝 0] fun x ↦ c * x^m) (k : Space) : coreDefect f k = 0 := by
  refine hf.defect_zero hm (fun r hr l ↦ ?_) k
  have ht : Tendsto (fun x ↦ r⁻¹ * x) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x ↦ r⁻¹ * x) by fun_prop).tendsto 0
  have hg := (hf.dilate hr).scalar (r^m)
  have ha := hf.sub hg
  have hs : AwayJet (f - fun x ↦ r^m * stretchProfile r f x) := by
    refine ⟨ha.smooth,?_,ha.compact⟩
    filter_upwards [he,he.comp_tendsto ht] with x hx hy
    change f (r⁻¹*x) = c*(r⁻¹*x)^m at hy
    simp only [Pi.sub_apply,stretchProfile,hx,hy,mul_pow,inv_pow]
    have h0 : r^m ≠ 0 := pow_ne_zero _ hr.ne'
    field_simp
    ring
  have hz : coreDefect (f - fun x ↦ r^m * stretchProfile r f x) l = 0 := by
    rw [coreDefect,hs.transform]
    ring
  rw [hf.defect_sub hg,(hf.dilate hr).defect_scalar,hf.defect_dilate hr] at hz
  exact sub_eq_zero.mp hz

end CoulombBEC
