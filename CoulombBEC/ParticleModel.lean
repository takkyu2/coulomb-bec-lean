module

public import CoulombBEC.ParticleShift

/-!
# A bounded field with small sensitivity to another label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

def together {N : ℕ} (r : Site) : Torus N := fun a ↦ r a.2

structure Control (b : Box) (a : Vec b) (δ C : ℝ) : Prop where
  cont : ∀ i, Continuous (a i)
  flat : ∀ i X r, a i (X+together r) = a i X
  size : ∀ i X, ‖a i X‖ ≤ δ
  second : ∀ i j, i ≠ j → ∀ X r, ‖a i (X+place j r)-a i X‖ ≤ C/b.density

def residue (b : Box) (F : FieldFn b.N) (r : Site) (a : Vec b) :=
  step b F r - times b a F

def Fitted (b : Box) (F : FieldFn b.N) (r : Site) (δ C e : ℝ) :=
  ∃ a : Vec b, Control b a δ C ∧ len b (residue b F r a) ≤ e

variable {u v : Vec b} {δ C e α D K : ℝ} {r s : Site}

theorem Control.ess (h : Control b u δ C) (i : Fin b.N) : Essential (u i) δ :=
  ⟨(h.cont i).aestronglyMeasurable,ae_of_all _ (h.size i)⟩

theorem Control.residue (h : Control b u δ C) (hF : MemLp F 2 volume) (r : Site) :
    Valid b (Walk.residue b F r u) :=
  (step_lp hF r).minus fun i ↦ (h.ess i).lp hF

theorem Control.pushed (h : Control b u δ C) (r : Site) : Control b (push b r u) δ C where
  cont i := (h.cont i).comp (continuous_id.add continuous_const)
  flat i X z := by simp only [push,add_right_comm X (together z),h.flat]
  size i _ := h.size i _
  second i j hij X z := by
    simp only [push]
    rw [add_right_comm]
    exact h.second i j hij _ _

theorem Control.plus (h : Control b u δ C) (k : Control b v α D) :
    Control b (u+v) (δ+α) (C+D) where
  cont i := (h.cont i).add (k.cont i)
  flat i X z := by simp only [Pi.add_apply,h.flat,k.flat]
  size i X := (norm_add_le _ _).trans (add_le_add (h.size i X) (k.size i X))
  second i j hij X z := by
    simp only [Pi.add_apply,add_div]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (h.second i j hij X z) (k.second i j hij X z))

end Walk

end CoulombBEC
