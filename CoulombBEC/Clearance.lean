module

public import CoulombBEC.EndpointResidual

/-!
# Uniform removal of the mask regularizer off the collision set
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def Clearance (ℓ ε : ℝ) (X : Torus N) :=
  ∀ i j, i ≠ j → 2*ε < sep ℓ i j X

theorem clearance_ae (hl : 0 < ℓ) : ∀ᵐ X : Torus N, Clearance ℓ 0 X := by
  have hz : ∀ᵐ z : Site, z ≠ 0 := by
    have hi := site_radial hl (fun r ↦ if r = 0 then (1:ℝ) else 0)
      (fun r hr ↦ ite_eq_right (by linarith))
    have he (r : ℝ) : r^2 * (if r = 0 then (1:ℝ) else 0) = 0 := by split <;> simp_all
    simp only [radius_eq_zero hl,he,integral_zero,mul_zero] at hi
    have hh : (volume : Measure Site).real {0} = 0 :=
      (integral_indicator_one (μ := volume) (measurableSet_singleton (0:Site))).symm.trans (by
        simpa [Set.indicator] using hi)
    simpa [ae_iff] using (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hh
  unfold Clearance
  refine ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun hn ↦ ?_
  filter_upwards [(relativeSite_preserving hn).quasiMeasurePreserving.ae hz] with X hx
  rw [mul_zero]
  exact lt_of_le_of_ne (sep_nn hl _ _ _) (fun he ↦ hx ((radius_eq_zero hl).mp he.symm))

namespace Clearance
variable (h : Clearance ℓ ε X)
include h

theorem around : ∀ᶠ Y in 𝓝 X, Clearance ℓ ε Y := by
  unfold Clearance
  refine eventually_all.mpr fun a ↦ eventually_all.mpr fun c ↦ eventually_all.mpr fun hn ↦ ?_
  exact (show Continuous (sep ℓ a c) from pair_radius_cont _ _ _).continuousAt.eventually
    (lt_mem_nhds (h a c hn))

theorem interior (he : 0 < ε) (hn : i ≠ j) : ε < sep ℓ i j X := by
  linarith [h i j hn]

theorem unmask (hl : 0 < ℓ) (he : 0 < ε) (i j : Fin N) :
    isolation ℓ (ε/2) i j X = isolation ℓ 0 i j X := by
  have hk (k) (hm : k ∈ spectators i j) : repel ℓ (ε/2) i k X = repel ℓ 0 i k X := by
    have hh := h i k (mem_spectators.mp hm).2.symm
    have ho : (ε/2)^2 ≤ flatSq ℓ i k X := by
      refine le_trans ?_ (flat_compare hl i k X).1
      nlinarith [pow_le_pow_left₀ (by positivity) hh.le 2]
    rw [repel,safeSq_off (half_pos he) ho,repel]
    simp [safeSq]
  simp only [isolation,Pi.smul_apply,Pi.mul_apply,surround,Finset.sum_apply,sum_congr rfl hk]

end Clearance

theorem Clearance.eventually {ℓ : ℝ} (h : Clearance ℓ 0 X) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Clearance ℓ ε X := by
  unfold Clearance
  refine eventually_all.mpr fun a ↦ eventually_all.mpr fun c ↦ eventually_all.mpr fun hn ↦ ?_
  exact eventually_nhdsWithin_of_eventually_nhds
    ((show Continuous (fun ε : ℝ ↦ 2*ε) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (h a c hn)))

end CoulombBEC
