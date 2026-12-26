module

public import CoulombBEC.LocalNet

/-!
# Finite potential probes and one spatial mass control the local variation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {T M : ℝ} {t : Finset Space}

def localDensity (b : Box) (z : Site) (X : Torus b.N) :=
  (∑ i, halfTail 3 (siteRadius b.side (site X i-z))) / b.density

def localOffset (b : Box) (z : Site) (X : Torus b.N) (v : Space) :=
  smoothPotential b X (z - shiftBy b.side v)

def fieldIncrement (b : Box) (z : Site) (v : Space) (X : Torus b.N) :=
  localOffset b z X v - smoothPotential b X z

theorem localDensity_nn (z : Site) (X : Torus b.N) : 0 ≤ localDensity b z X :=
  div_nonneg (sum_nonneg fun _ _ ↦ (halfTail_pos _ (radius_nn b.side_pos _)).le)
    b.density_pos.le

theorem localDensity_cont (b : Box) (z : Site) : Continuous (localDensity b z) :=
  (continuous_finsetSum _ fun i _ ↦ (halfTail_cont 3 b.side_pos).comp
    ((continuous_site i).sub continuous_const)).div_const _

theorem shiftBy_cont (ℓ : ℝ) : Continuous (shiftBy ℓ) :=
  continuous_pi fun a ↦ by unfold shiftBy; fun_prop

theorem localOffset_cont (hl : 1 < b.side/2) (z : Site) (X : Torus b.N) :
    Continuous (localOffset b z X) :=
  (smoothPotential_space hl X).comp (continuous_const.sub (shiftBy_cont b.side))

theorem fieldIncrement_cont (hl : 1 < b.side/2) (z : Site) (v : Space) :
    Continuous (fieldIncrement b z v) :=
  (smoothPotential_cont hl _).sub (smoothPotential_cont hl _)

theorem localOffset_third (ht : 1 ≤ T) (hl : 3*T < b.side/2) (z : Site) (X : Torus b.N) :
    ThirdControl T (signalCost T * localDensity b z X) (localOffset b z X) := by
  refine ⟨ht,mul_nonneg (signalCost_nn ht) (localDensity_nn _ _),fun u v hu hv ↦ ?_⟩
  let V := fun i w ↦ fineSignal b.side (site X i-z + shiftBy b.side w)
  have he (w : Space) : localOffset b z X w = (∑ i, V i w) / b.density := by
    unfold localOffset smoothPotential V
    exact congrArg (· / b.density) (sum_congr rfl fun i _ ↦ congrArg _ (by abel))
  have hh : thirdStep (localOffset b z X) u v = (∑ i, thirdStep (V i) u v) / b.density := by
    simp only [thirdStep,he,← mul_div_assoc,← sub_div,← add_div,
      sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [hh,abs_div,abs_of_pos b.density_pos,localDensity,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun i _ ↦ signal_third ht hl (site X i-z) hu hv)) b.density_pos.le

theorem localOffset_bound (ht : 1 ≤ T) (hl : 3*T < b.side/2) (hn : ProbeNet t)
    (z : Site) (X : Torus b.N) (hm : 0 ≤ M) (hh : ∀ v ∈ t, |fieldIncrement b z v X| ≤ M)
    (x : Site) (hx : siteRadius b.side (x-z) ≤ T) :
    |smoothPotential b X x - smoothPotential b X z| ≤
      netFactor T * (M + signalCost T * localDensity b z X) := by
  have h₀ : localOffset b z X 0 = smoothPotential b X z := by simp [localOffset]
  have he := (localOffset_third ht hl z X).net (localOffset_cont (by linarith) z X)
    hn hm (fun v hv ↦ by rw [h₀]; exact hh v hv)
  have hy := he (siteLift b.side (z-x)) (by
    rw [lift_norm b.side_pos,radius_flip]; exact hx)
  rw [h₀,localOffset,lift_shift b.side_pos,sub_sub_cancel] at hy
  exact hy

end CoulombBEC
