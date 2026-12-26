module

public import CoulombBEC.RadialDilation

/-!
# Removing the inner cutoff and recovering the point source of strength four pi
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set
open scoped ContDiff

def coreDefect (f : ℝ → ℝ) (k : Space) :=
  radTransform (deriv (deriv f)) k + ‖k‖^2 * radTransform f k

variable {f g : ℝ → ℝ} {R : ℝ}

theorem CoreRegular.deriv_sub (hf : CoreRegular f) (hg : CoreRegular g) :
    deriv (f - g) = deriv f - deriv g :=
  funext fun x ↦ ((hf.diff x).sub (hg.diff x)).deriv

theorem FlatCore.same_defect (hf : FlatCore f) (hg : FlatCore g) (k : Space) :
    coreDefect f k = coreDefect g k := by
  have h := (hf.subtract hg).transform k
  rw [hf.deriv_sub hg.toCoreRegular,hf.next.deriv_sub hg.next,
    hf.next.next.transform_sub hg.next.next,hf.transform_sub hg.toCoreRegular] at h
  unfold coreDefect
  linarith only [h]

theorem FlatCore.defect_smul (hf : FlatCore f) (hR : 0 < R) (k : Space) :
    coreDefect f k = coreDefect f (R • k) := by
  rw [hf.same_defect (hf.stretch hR) k,coreDefect,coreDefect,hf.stretch_laplace hR,
    stretch_transform hR,norm_smul,norm_of_nonneg hR.le]
  ring

theorem FlatCore.charge (hf : FlatCore f) :
    radTransform (deriv (deriv f)) 0 = 4 * π := by
  let g : ℝ → ℝ := fun r ↦ r * deriv f r - f r
  have hd (r : ℝ) : deriv g r = r * deriv (deriv f) r := by
    have h := (((hasDerivAt_id' r).mul (hf.next.diff r)).sub (hf.diff r)).deriv
    change deriv g r = _ at h
    rw [h]
    ring
  have hs : HasCompactSupport g :=
    (hf.next.compact.mul_left (f := id)).sub hf.compact
  have hc : ContDiff ℝ 1 g :=
    ((contDiff_id.mul hf.next.smooth).sub hf.smooth).of_le (by simp)
  have h0 : f 0 = 1 := hf.flat.eq_of_nhds
  have he := HasCompactSupport.integral_Ioi_deriv_eq hc hs 0
  simp only [radTransform,inner_zero_right,cos_zero,one_mul]
  rw [radial_space]
  suffices (∫ r : ℝ in Ioi 0, r^2 * radQuot (deriv (deriv f)) r) = 1 by
    rw [this,mul_one]
  refine Eq.trans (b := ∫ r in Ioi 0, deriv g r)
    (setIntegral_congr_fun measurableSet_Ioi ?_) ?_
  · intro r hr
    have h : 0 < r := hr
    change r^2 * radQuot (deriv (deriv f)) r = deriv g r
    rw [hd,radQuot]
    field_simp
  · rw [he]; simp [g,h0]

theorem FlatCore.point_charge (hf : FlatCore f) (k : Space) :
    radTransform (deriv (deriv f)) k + ‖k‖^2 * radTransform f k = 4 * π := by
  have hc : Continuous (coreDefect f) :=
    hf.next.next.continuous.add ((continuous_norm.pow 2).mul hf.continuous)
  have ht : Tendsto (fun s : ℝ ↦ coreDefect f (s • k)) (𝓝[>] 0) (𝓝 (4 * π)) := by
    have h := (hc.comp (continuous_id.smul (continuous_const (y := k)))).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0)
    simpa [ContinuousWithinAt,Function.comp_def,coreDefect,hf.charge] using h
  have he : Tendsto (fun _ : ℝ ↦ coreDefect f k) (𝓝[>] 0) (𝓝 (4 * π)) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with R hR
    exact (hf.defect_smul hR k).symm
  exact tendsto_nhds_unique tendsto_const_nhds he

end CoulombBEC
