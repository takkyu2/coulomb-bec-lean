module

public import CoulombBEC.DefectScaling
public import CoulombBEC.CoulombCut

/-!
# A positive cloud may extend to the origin without changing the source charge
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real Set
open scoped ContDiff
variable {f g : ℝ → ℝ} {R c : ℝ}

theorem CoreRegular.strip_power (hf : CoreRegular f) (m : ℕ) (hm : m ≠ 0) (c : ℝ) :
    ∃ g, CoreRegular g ∧ g =ᶠ[𝓝 0] (fun r ↦ f r - c*r^m) ∧
      ∀ k, coreDefect g k = coreDefect f k := by
  let u := fun r : ℝ ↦ (c*r^m)*unitCore r
  have hu : CoreRegular u :=
    ⟨(contDiff_const.mul (contDiff_id.pow m)).mul unitCore_flat.smooth,
      unitCore_flat.compact.mul_left⟩
  have he : u =ᶠ[𝓝 0] fun r ↦ c*r^m := by
    filter_upwards [unitCore_flat.flat] with r hr
    simp only [u,hr,mul_one]
  refine ⟨f-u,hf.sub hu,?_,fun k ↦ ?_⟩
  · exact Filter.EventuallyEq.rfl.sub he
  · rw [hf.defect_sub hu,hu.power_defect hm he,sub_zero]

theorem CoreRegular.cubic_source (hf : CoreRegular f) {a b : ℝ}
    (he : f =ᶠ[𝓝 0] fun r ↦ 1 + a*r + b*r^3) (k : Space) :
    coreDefect f k = 4*π := by
  obtain ⟨g,hg,he',hk⟩ := hf.strip_power 3 (by decide) b
  obtain ⟨u,hu,hu',hl⟩ := hg.strip_power 1 (by decide) a
  have hc : FlatCore u := by
    refine ⟨hu,?_⟩
    filter_upwards [he,he',hu'] with r hr hs ht
    rw [ht,hs,hr]
    ring
  rw [← hk,← hl]
  exact hc.point_charge k

end CoulombBEC
