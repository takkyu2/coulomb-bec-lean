module

public import CoulombBEC.ModelComposition
public import CoulombBEC.Displacement

/-!
# Adding short positive steps with only a linear accumulation of residuals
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

variable {r s : Site} {δ C L : ℝ}

theorem axis_add (ℓ x y : ℝ) (a : Fin 3) :
    axisShift ℓ (x+y) a = axisShift ℓ x a + axisShift ℓ y a := by
  funext j
  by_cases h : j = a
  · subst j
    simp [axisShift,add_div]
  simp [axisShift,h]

theorem axis_neg (ℓ x : ℝ) (a : Fin 3) :
    axisShift ℓ (-x) a = -axisShift ℓ x a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← axis_add,neg_add_cancel]
  simp [axisShift]

theorem axis_zero (ℓ : ℝ) (a : Fin 3) : axisShift ℓ 0 a = 0 := by simp [axisShift]

theorem len_step_join (hf : MemLp F 2 volume) (r s : Site) :
    len b (step b F (r+s)) ≤ len b (step b F r) + len b (step b F s) := by
  have he : step b F (r+s) = step b F r + push b r (step b F s) := by
    funext i X
    simp only [step,push,increment,translateAt,place_add,Pi.add_apply,add_assoc]
    abel
  rw [he]
  exact (len_add (step_lp hf r) ((step_lp hf s).pushing r)).trans_eq (by rw [len_push])

theorem repeat_motion (hf : MemLp F 2 volume) (a : Fin 3) (hδ : 0 ≤ δ)
    {t : ℝ} (ht : 0 < t)
    (hh : Fitted b F (axisShift b.side t a) (t*δ) (t*C) (t*δ))
    (n : ℕ) (hl : ∀ k : ℕ, k < n → len b (step b F (axisShift b.side (k*t) a)) ≤ L) :
    Fitted b F (axisShift b.side (n*t) a) (n*t*δ) (n*t*C) (n*t*δ*(1+L)) := by
  induction n with
  | zero => simpa [axis_zero] using fitted_zero b F
  | succ n ih =>
    have hg := (ih fun k hk ↦ hl k (by omega)).join hh hf (mul_nonneg ht.le hδ) (hl n (by omega))
    rw [← axis_add] at hg
    push_cast
    convert hg using 1 <;> ring_nf

end Walk

end CoulombBEC
