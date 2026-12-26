module

public import CoulombBEC.BoundedWave

/-!
# Calculus of bounded coordinate multipliers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a : Axis N} {U V P Q : FieldFn N}

theorem AxisJet.mk' (hu : BoundedWave U) (hv : BoundedWave V)
    (hd : ∀ X t, HasDerivAt (fun s ↦ U (X + displacement ℓ s a))
      (Complex.I * V (X + displacement ℓ t a)) t) : AxisJet ℓ a U V :=
  ⟨hu.meas,hv.meas,hu.bound,hv.bound,hd⟩

theorem AxisJet.const (ℓ : ℝ) (a : Axis N) (z : ℂ) :
    AxisJet ℓ a (fun _ ↦ z) 0 := by
  apply mk' (BoundedWave.const z) (BoundedWave.const 0)
  intro X t
  simp only [mul_zero]
  exact hasDerivAt_const _ _

theorem AxisJet.smul (hu : AxisJet ℓ a U P) (c : ℂ) : AxisJet ℓ a (c • U) (c • P) := by
  apply mk' (hu.val.smul c) (hu.coeff.smul c)
  intro X t
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm Complex.I c]
  exact (hu.diff X t).const_mul c

theorem AxisJet.add (hu : AxisJet ℓ a U P) (hv : AxisJet ℓ a V Q) :
    AxisJet ℓ a (U + V) (P + Q) := by
  apply mk' (hu.val.add hv.val) (hu.coeff.add hv.coeff)
  intro X t
  simp only [Pi.add_apply,mul_add]
  exact (hu.diff X t).add (hv.diff X t)

theorem AxisJet.mul (hu : AxisJet ℓ a U P) (hv : AxisJet ℓ a V Q) :
    AxisJet ℓ a (U * V) (P * V + U * Q) := by
  apply mk' (hu.val.mul hv.val) ((hu.coeff.mul hv.val).add (hu.val.mul hv.coeff))
  intro X t
  simp only [Pi.mul_apply,Pi.add_apply,mul_add,← mul_assoc]
  rw [mul_comm Complex.I (U _),mul_assoc (U _)]
  exact (hu.diff X t).mul (hv.diff X t)

theorem AxisJet.sum {ι : Type*} {s : Finset ι} {f g : ι → FieldFn N}
    (h : ∀ i ∈ s, AxisJet ℓ a (f i) (g i)) :
    AxisJet ℓ a (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact const ℓ a 0
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem AxisJet.phase (ℓ : ℝ) (a : Axis N) (k : Config N) :
    AxisJet ℓ a (character k) ((component ℓ k a:ℂ) • (character k : FieldFn N)) := by
  apply mk' (BoundedWave.phase k) ((BoundedWave.phase k).smul _)
  intro X t
  simp only [Pi.smul_apply,smul_eq_mul,character_translate,displacement_phase,Complex.ofReal_mul]
  have ht := ((((hasDerivAt_id' t).ofReal_comp.const_mul (component ℓ k a:ℂ)).const_mul
    Complex.I).cexp.const_mul (character k X))
  convert ht using 1
  push_cast
  ring

end CoulombBEC
