module

public import CoulombBEC.SmoothJets

/-!
# Local coordinates for pair profiles across all labelled directions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ : ℝ} {i j : Fin N}

def siteDiff (i j : Fin N) (x : Positions N) : Space :=
  WithLp.toLp 2 (fun a ↦ x (i,a) - x (j,a))

theorem shift_pair (ℓ : ℝ) (i j : Fin N) (x : Positions N) :
    relativeSite i j (wrap ℓ x) = shiftBy ℓ (siteDiff i j x) := by
  funext a
  simp only [siteDiff,relativeSite,site,Pi.sub_apply,wrap,shiftBy,WithLp.ofLp_toLp,
    sub_div,AddCircle.coe_sub]

theorem shift_linear (ℓ : ℝ) (x y : Space) :
    shiftBy ℓ (x+y) = shiftBy ℓ x + shiftBy ℓ y := by
  funext a
  simp [shiftBy,add_div]

theorem shift_negative (ℓ : ℝ) (x : Space) : shiftBy ℓ (-x) = -shiftBy ℓ x := by
  funext a
  simp [shiftBy,neg_div]

@[fun_prop] theorem siteDiff_smooth (i j : Fin N) :
    ContDiff ℝ ∞ (siteDiff i j) := by
  rw [contDiff_piLp]
  intro a
  simp only [siteDiff,WithLp.ofLp_toLp]
  fun_prop

theorem pair_chart (hl : 0 < ℓ) (i j : Fin N) {x : Positions N}
    (hx : siteRadius ℓ (relativeSite i j (wrap ℓ x)) < ℓ/2) :
    ∀ᶠ y in 𝓝 x, liftPair ℓ i j (wrap ℓ y) =
      liftPair ℓ i j (wrap ℓ x) + (siteDiff i j y - siteDiff i j x) := by
  let u := liftPair ℓ i j (wrap ℓ x)
  have h : Continuous (fun y ↦ ‖u + (siteDiff i j y - siteDiff i j x)‖) :=
    (continuous_const.add ((siteDiff_smooth i j).continuous.sub continuous_const)).norm
  have hu : ‖u + (siteDiff i j x - siteDiff i j x)‖ < ℓ/2 := by
    simpa only [u,sub_self,add_zero,liftPair,lift_norm hl] using hx
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds hu)] with y hy
  have he : shiftBy ℓ (u + (siteDiff i j y - siteDiff i j x)) = relativeSite i j (wrap ℓ y) := by
    rw [shift_linear,show shiftBy ℓ u = _ from lift_shift hl (relativeSite i j (wrap ℓ x)),
      sub_eq_add_neg,shift_linear,shift_negative,shift_pair,shift_pair]
    abel
  exact (congrArg (siteLift ℓ) he.symm).trans (shift_lift_small hl hy)

def pairSign (i j k : Fin N) : ℝ := (if k=i then 1 else 0) - (if k=j then 1 else 0)

theorem diff_axis (i j : Fin N) (x : Positions N) (a : Axis N) (t : ℝ) :
    siteDiff i j (x + t • axisBasis a) - siteDiff i j x =
      (t * pairSign i j a.1) • axisUnit a.2 := by
  obtain ⟨k,c⟩ := a
  ext b
  by_cases h : c=b
  · subst b
    simp [siteDiff,axisBasis,axisUnit,Pi.single_apply,pairSign,eq_comm]
    split_ifs <;> ring
  simp [siteDiff,axisBasis,axisUnit,Pi.single_apply,Ne.symm h]

end CoulombBEC
