module

public import CoulombBEC.SiteSwap

/-!
# Replacing one labelled coordinate removes its old gradient exactly
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ E : ℝ} {i j : Fin N} {W : Torus N → ℝ} {F : FieldFn N}

def freezeAt (i : Fin N) (z : Site) (F : FieldFn N) : FieldFn N := fun X ↦ F (replace X i z)

theorem BoxSmooth.freeze (hf : BoxSmooth ℓ F) (hl : 0 < ℓ) (i : Fin N) (z : Site) :
    BoxSmooth ℓ (freezeAt i z F) := by
  obtain ⟨y,hy⟩ := wrap_onto hl (place i z)
  let p (x : Positions N) (a : Axis N) := if a.1 = i then y a else x a
  have hs : ContDiff ℝ ∞ p := by
    refine contDiff_pi.mpr fun a ↦ ?_
    by_cases ha : a.1 = i <;> simp only [p,ha,↓reduceIte] <;> fun_prop
  have he : freezeAt i z F ∘ wrap ℓ = (F ∘ wrap ℓ) ∘ p := by
    funext x
    simp only [freezeAt,Function.comp_apply]
    congr 1
    funext a
    obtain ⟨j,c⟩ := a
    by_cases hj : j = i
    · subst j
      change site (replace (wrap ℓ x) i z) i c = _
      rw [site_replace]
      have hh := congrFun (congrArg (fun X ↦ site X i) hy) c
      rw [site_place] at hh
      simpa [site,wrap,p] using hh.symm
    change site (replace (wrap ℓ x) i z) j c = _
    rw [site_replace_ne _ hj _]
    simp [wrap,p,hj,site]
  rw [BoxSmooth,he]
  exact ContDiff.comp hf hs

theorem disp_other (ℓ t : ℝ) (a : Axis N) (hi : i ≠ a.1) :
    site (displacement ℓ t a) i = 0 := by
  funext c
  have he : (i,c) ≠ a := fun hh ↦ hi (congrArg Prod.fst hh)
  simp [displacement,site,Pi.single_eq_of_ne he]

theorem freeze_same (i : Fin N) (z : Site) (X : Torus N) (ℓ t : ℝ) (c : Three) :
    replace (X + displacement ℓ t (i,c)) i z = replace X i z := by
  refine eq_of_sites fun j ↦ ?_
  by_cases hj : j = i
  · simp [hj]
  rw [site_replace_ne _ hj _,site_replace_ne _ hj _,site_add,
    disp_other _ _ _ hj,add_zero]

theorem freeze_other (a : Axis N) (hi : i ≠ a.1) (z : Site) (X : Torus N) (ℓ t : ℝ) :
    replace (X + displacement ℓ t a) i z = replace X i z + displacement ℓ t a := by
  rw [replace,replace,site_add,disp_other _ _ _ hi,add_zero]
  abel

theorem freeze_partial (ℓ : ℝ) (a : Axis N) (i : Fin N) (z : Site) (F : FieldFn N) (X : Torus N) :
    axisD ℓ a (freezeAt i z F) X =
      if i = a.1 then 0 else axisD ℓ a F (replace X i z) := by
  obtain ⟨j,c⟩ := a
  by_cases h : i = j
  · subst j
    simp [axisD,freezeAt,freeze_same]
  simp only [axisD,freezeAt,freeze_other (i:=i) (j,c) h,ite_eq_right h]

end CoulombBEC
