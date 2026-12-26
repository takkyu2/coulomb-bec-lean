module

public import CoulombBEC.GroundTransform
public import CoulombBEC.FourierShift

/-!
# Real Fourier polynomials and their momentum derivatives, with the convention of move
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ}

/-- The derivative symbol of exp(-i v·X) is +v, so the differential operator
is i times the ordinary physical gradient. The coefficients are real but
the values at a configuration may be complex. -/
inductive Observable (ℓ : ℝ) :
    FieldFn N → (Axis N → FieldFn N) → Prop
  | phase (v : Config N) :
      Observable ℓ (fun X ↦ character (-v) X)
        (fun a X ↦ (component ℓ v a : ℂ) * character (-v) X)
  | scale {F dF} (r : ℝ) : Observable ℓ F dF →
      Observable ℓ (fun X ↦ (r : ℂ) * F X) (fun a X ↦ (r : ℂ) * dF a X)
  | add {F G dF dG} : Observable ℓ F dF → Observable ℓ G dG →
      Observable ℓ (fun X ↦ F X + G X) (fun a X ↦ dF a X + dG a X)

namespace Observable

variable {F G : FieldFn N} {dF dG : Axis N → FieldFn N}

theorem congr (h : Observable ℓ F dF) (he : ∀ X, F X = G X) (hd : ∀ a X, dF a X = dG a X) :
    Observable ℓ G dG := by
  rwa [← funext he,← funext fun a ↦ funext (hd a)]

theorem constant (ℓ : ℝ) (r : ℝ) :
    Observable ℓ (fun _ : Torus N ↦ (r:ℂ)) (fun _ _ ↦ 0) := by
  apply (scale r (phase (ℓ := ℓ) (0 : Config N))).congr
  · simp
  · simp [component]

theorem sub (hf : Observable ℓ F dF) (hg : Observable ℓ G dG) :
    Observable ℓ (fun X ↦ F X - G X) (fun a X ↦ dF a X - dG a X) := by
  apply (hf.add (hg.scale (-1))).congr <;> simp [sub_eq_add_neg]

theorem sum {ι : Type*} {U : ι → FieldFn N} {dU : ι → Axis N → FieldFn N}
    (s : Finset ι) (h : ∀ i ∈ s, Observable ℓ (U i) (dU i)) :
    Observable ℓ (fun X ↦ ∑ i ∈ s, U i X) (fun a X ↦ ∑ i ∈ s, dU i a X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (N := N) ℓ 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem cont (h : Observable ℓ F dF) : Continuous F ∧ ∀ a, Continuous (dF a) := by
  induction h with
  | phase v => exact ⟨(character _).continuous,fun a ↦ continuous_const.mul (character _).continuous⟩
  | scale r _ ih => exact ⟨continuous_const.mul ih.1,fun a ↦ continuous_const.mul (ih.2 a)⟩
  | add _ _ ih ik => exact ⟨ih.1.add ik.1,fun a ↦ (ih.2 a).add (ik.2 a)⟩

theorem conjugate (h : Observable ℓ F dF) :
    Observable ℓ (fun X ↦ conj (F X)) (fun a X ↦ -conj (dF a X)) := by
  induction h with
  | phase v =>
    apply (phase (ℓ := ℓ) (-v)).congr
    · simp [character_neg]
    · simp [component,character_neg]
  | scale r _ ih => apply (scale r ih).congr <;> simp
  | add _ _ ih ik => apply (ih.add ik).congr <;> simp [add_comm]

theorem mul (h : Observable ℓ F dF) (k : Observable ℓ G dG) :
    Observable ℓ (fun X ↦ F X * G X)
      (fun a X ↦ dF a X * G X + F X * dG a X) := by
  induction h with
  | phase u =>
    induction k with
    | phase v =>
      apply (phase (ℓ := ℓ) (u+v)).congr
      · simp only [neg_add,character_add,forall_const]
      · intro a X
        rw [component_add,neg_add,character_add,Complex.ofReal_add]
        ring
    | scale r _ ih => apply (scale r ih).congr <;> intros <;> ring
    | add _ _ ih ik => apply (ih.add ik).congr <;> intros <;> ring
  | scale r _ ih => apply (scale r ih).congr <;> intros <;> ring
  | add _ _ ih ik => apply (ih.add ik).congr <;> intros <;> ring

end Observable

end CoulombBEC
