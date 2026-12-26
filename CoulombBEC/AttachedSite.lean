module

public import CoulombBEC.PhysicalProfiles
public import CoulombBEC.AllocationCost

/-!
# Pull back a two-particle test by holding one site fixed
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ s R : ℝ} {i j : Fin N} {z : Site} {X : Torus N}
open scoped ContDiff

def siteFrame (u z : Site) : Torus 2 := fun a ↦ if a.1 = 0 then u a.2 else z a.2

theorem frame_rel (u z : Site) : relativeSite 0 1 (siteFrame u z) = u-z := by
  funext a
  simp [relativeSite,site,siteFrame]

def anchored (i : Fin N) (z : Site) (G : Torus 2 → ℝ) (X : Torus N) :=
  G (siteFrame (site X i) z)

theorem BoxSmooth.anchor {G : Torus 2 → ℝ} (h : BoxSmooth ℓ G) (hl : 0 < ℓ)
    (i : Fin N) (z : Site) : BoxSmooth ℓ (anchored i z G) := by
  let p := fun (x : Positions N) (a : Axis 2) ↦
    if a.1 = 0 then x (i,a.2) else siteLift ℓ z a.2
  have hp : ContDiff ℝ ∞ p := by
    refine contDiff_pi.mpr fun a ↦ ?_
    by_cases ha : a.1 = 0 <;> simp only [p,ha,↓reduceIte] <;> fun_prop
  have he (x : Positions N) : siteFrame (site (wrap ℓ x) i) z = wrap ℓ (p x) := by
    funext a
    by_cases ha : a.1 = 0
    · simp [siteFrame,ha,p,site,wrap]
    simp only [siteFrame,ha,ite_false,wrap,p]
    exact (congrFun (lift_shift hl z) a.2).symm
  rw [BoxSmooth,show anchored i z G ∘ wrap ℓ = (G ∘ wrap ℓ) ∘ p from
    funext fun x ↦ congrArg G (he x)]
  exact ContDiff.comp h hp

theorem anchor_D (ℓ : ℝ) (G : Torus 2 → ℝ) (i : Fin N) (z : Site) (X : Torus N)
    (k : Fin N) (a : Three) :
    axisD ℓ (k,a) (anchored i z G) X =
      if k = i then axisD ℓ (0,a) G (siteFrame (site X i) z) else 0 := by
  by_cases hk : k = i
  · subst k
    have he (t : ℝ) : siteFrame (site (X+displacement ℓ t (i,a)) i) z =
        siteFrame (site X i) z + displacement ℓ t (0,a) := by
      funext ⟨j,c⟩
      simp only [siteFrame,site,displacement,Pi.single_apply,Prod.mk.injEq,
        true_and,Pi.add_apply]
      by_cases hj : j = 0 <;> simp [hj]
    simp only [axisD,anchored,he,ite_true]
  · simp [axisD,anchored,hk,disp_other ℓ _ (k,a) (Ne.symm hk)]

end CoulombBEC
