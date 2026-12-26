module

public import CoulombBEC.OrderedPairs
public import CoulombBEC.MomentumRules

/-!
# Translations and physical derivatives of functions of a single displacement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N}
variable {k : Fin N} {U V : FieldFn N}

def PairLocal (i j : Fin N) (U : FieldFn N) : Prop :=
  ∀ X Y, relativeSite i j X = relativeSite i j Y → U X = U Y

theorem relative_add (i j : Fin N) (X Y : Torus N) :
    relativeSite i j (X+Y) = relativeSite i j X + relativeSite i j Y := by
  simp only [relativeSite,site_add]
  abel

theorem relative_shift (hn : i ≠ j) (ℓ t : ℝ) (k : Fin N) (a : Three) (X : Torus N) :
    relativeSite i j (X + displacement ℓ t (k,a)) =
      relativeSite i j (X + displacement ℓ (pairSign i j k * t) (i,a)) := by
  rw [relativeSite_displace hn,← place_axis]
  by_cases hi : k = i
  · subst k
    simp [pairSign,hn,relativeSite,site_place_ne _ hn.symm]
    abel
  by_cases hj : k = j
  · subst k
    have hh : axisShift ℓ (-t) a = -axisShift ℓ t a := by
      ext c
      by_cases hc : c = a <;> simp [axisShift,hc,Pi.single_eq_of_ne,neg_div]
    simp [pairSign,hn.symm,relativeSite,site_place_ne _ hn,hh]
    abel
  simp [pairSign,hi,hj,relativeSite,site_place_ne _ (Ne.symm hi),site_place_ne _ (Ne.symm hj),
    shift_axis_zero]

namespace PairLocal
variable (h : PairLocal i j U)
include h

theorem p (ℓ : ℝ) (a : Axis N) : PairLocal i j (pD ℓ a U) := by
  intro X Y he
  have hh : (fun t ↦ U (X + displacement ℓ t a)) = (fun t ↦ U (Y + displacement ℓ t a)) :=
    funext fun t ↦ h _ _ (by rw [relative_add,relative_add,he])
  simp only [pD,Pi.smul_apply,axisD,hh]

theorem sign (hn : i ≠ j) (ℓ : ℝ) (a : Axis N) :
    pD ℓ a U = (pairSign i j a.1:ℂ) • pD ℓ (i,a.2) U := by
  obtain ⟨k,c⟩ := a
  funext X
  have hh : (fun t ↦ U (X + displacement ℓ t (k,c))) =
      (fun t ↦ U (X + displacement ℓ (pairSign i j k * t) (i,c))) :=
    funext fun t ↦ h _ _ (relative_shift hn _ _ _ _ _)
  simp only [pD,Pi.smul_apply,axisD,hh,deriv_comp_mul_left (pairSign i j k)
    (fun t ↦ U (X + displacement ℓ t (i,c))),mul_zero,Complex.real_smul,smul_eq_mul]
  ring

theorem scale (z : ℂ) : PairLocal i j (z • U) := fun X Y he ↦ by
  simp only [Pi.smul_apply,h X Y he]

end PairLocal

theorem PairLocal.sum {ι : Type*} {s : Finset ι} {G : ι → FieldFn N}
    (h : ∀ t ∈ s, PairLocal i j (G t)) : PairLocal i j (∑ t ∈ s, G t) := by
  intro X Y he
  rw [Finset.sum_apply,Finset.sum_apply]
  exact sum_congr rfl fun t ht ↦ h t ht X Y he

end CoulombBEC
