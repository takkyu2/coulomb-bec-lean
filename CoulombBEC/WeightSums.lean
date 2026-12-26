module

public import CoulombBEC.AxisWeights

/-!
# Subadditivity and localization of coordinate derivative weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {𝕂 : Type} [RCLike 𝕂] {U V : Torus N → 𝕂} {n : ℕ}

namespace ScalePoint

variable (x : ScalePoint N)

theorem weights_congr (h : U =ᶠ[𝓝 x.pos] V) (n : ℕ) :
    x.size n U = x.size n V ∧ ∀ b, x.mark b n U = x.mark b n V := by
  induction n generalizing U V with
  | zero => simp only [size,mark,h.eq_of_nhds,implies_true,and_self]
  | succ n ih =>
    have hh (a) := ih (axisD_congr h x.side a)
    simp only [size,mark,h.eq_of_nhds,fun a ↦ (hh a).1,fun a b ↦ (hh a).2 b,
      implies_true,and_self]

theorem weights_const (n : ℕ) (u : 𝕂) :
    x.size n (fun _ ↦ u) = ‖u‖ ∧ ∀ b, x.mark b n (fun _ ↦ u) = 0 := by
  induction n generalizing u with
  | zero => simp [size,mark]
  | succ n ih =>
    have hx : x.size n (0 : Torus N → 𝕂) = 0 := (ih 0).1.trans norm_zero
    have hy (b) : x.mark b n (0 : Torus N → 𝕂) = 0 := (ih 0).2 b
    simp [size,mark,axisD_const,hx,hy]

theorem weights_zero (h : U =ᶠ[𝓝 x.pos] 0) (n : ℕ) :
    x.size n U = 0 ∧ ∀ b, x.mark b n U = 0 := by
  have he := x.weights_congr h n
  exact ⟨he.1.trans ((x.weights_const n (0:𝕂)).1.trans norm_zero),
    fun b ↦ (he.2 b).trans ((x.weights_const n (0:𝕂)).2 b)⟩

theorem size_add (hu : BoxSmooth x.side U) (hv : BoxSmooth x.side V) (n : ℕ) :
    x.size n (U+V) ≤ x.size n U + x.size n V := by
  induction n generalizing U V with
  | zero => exact norm_add_le _ _
  | succ n ih =>
    rw [size]
    refine max_le ((norm_add_le _ _).trans (add_le_add (x.val_le _ _) (x.val_le _ _))) ?_
    simp_rw [hu.d_add hv x.hl]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ih (hu.d a) (hv.d a)) x.hr.le).trans ?_
    rw [sum_add_distrib,mul_add]
    exact add_le_add (x.size_d _ _) (x.size_d _ _)

theorem mark_add (hu : BoxSmooth x.side U) (hv : BoxSmooth x.side V) (b : Axis N) (n : ℕ) :
    x.mark b n (U+V) ≤ x.mark b n U + x.mark b n V := by
  induction n generalizing U V with
  | zero => simp [mark]
  | succ n ih =>
    rw [mark]
    simp_rw [hu.d_add hv x.hl]
    apply max_le
    · refine (mul_le_mul_of_nonneg_left (x.size_add (hu.d b) (hv.d b) _) x.hr.le).trans ?_
      rw [mul_add]
      exact add_le_add (x.mark_first _ _ _) (x.mark_first _ _ _)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ ih (hu.d a) (hv.d a)) x.hr.le).trans ?_
    rw [sum_add_distrib,mul_add]
    exact add_le_add (x.mark_d _ _ _) (x.mark_d _ _ _)

theorem weights_sum {ι : Type*} {s : Finset ι} {F : ι → Torus N → 𝕂}
    (h : ∀ i ∈ s, BoxSmooth x.side (F i)) (n : ℕ) :
    x.size n (∑ i ∈ s, F i) ≤ ∑ i ∈ s, x.size n (F i) ∧
    ∀ b, x.mark b n (∑ i ∈ s, F i) ≤ ∑ i ∈ s, x.mark b n (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he := x.weights_zero (U := (0 : Torus N → 𝕂)) EventuallyEq.rfl n
    simp only [sum_empty,he.1,he.2,le_refl,implies_true,and_self]
  | @insert i s hi ih =>
    have hx := h i (mem_insert_self _ _)
    have hy := fun j hj ↦ h j (mem_insert_of_mem hj)
    have he := ih hy
    simp only [sum_insert hi]
    exact ⟨(x.size_add hx (BoxSmooth.sum hy) n).trans (add_le_add le_rfl he.1),
      fun b ↦ (x.mark_add hx (BoxSmooth.sum hy) b n).trans (add_le_add le_rfl (he.2 b))⟩

end ScalePoint

end CoulombBEC
