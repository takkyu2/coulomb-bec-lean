module

public import CoulombBEC.ShapeDerivative
public import CoulombBEC.WeightScales

/-!
# Scaled compact profiles have bounded derivatives in six active coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ M s : ℝ} {f : Space → ℝ}

theorem pairSign_sum (i j : Fin N) : ∑ k, |pairSign i j k| ≤ 2 := by
  have hh (k : Fin N) : |pairSign i j k| ≤
      (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
    unfold pairSign
    split_ifs <;> norm_num
  simpa [sum_add_distrib,show (2:ℝ) = 1+1 by norm_num] using sum_le_sum (s := univ) fun k _ ↦ hh k

def supShape (f : Space → ℝ) := sSup (Set.range fun y ↦ ‖f y‖)

theorem LocalShape.sup (h : LocalShape f) (x : Space) : ‖f x‖ ≤ supShape f := by
  obtain ⟨C,hc⟩ := h.bound
  exact le_csSup ⟨C,Set.forall_mem_range.mpr hc⟩ ⟨x,rfl⟩

def shapeCost (M : ℝ) : ℕ → (Space → ℝ) → ℝ
  | 0, f => supShape f
  | n+1, f => supShape f + 2*M*(∑ a, shapeCost M n (partial3 a f))

theorem shapeCost_nn (h : LocalShape f) (hm : 0 ≤ M) (n : ℕ) : 0 ≤ shapeCost M n f := by
  induction n generalizing f with
  | zero => exact (norm_nonneg _).trans (h.sup 0)
  | succ n ih =>
    rw [shapeCost]
    exact add_nonneg ((norm_nonneg _).trans (h.sup 0)) (mul_nonneg (by positivity)
      (sum_nonneg fun a _ ↦ ih (h.next a)))

namespace ScalePoint

variable (x : ScalePoint N)

theorem size_shape (h : LocalShape f) (hs : 0 < s) (hr : s < x.side/2) (hm : x.r/s ≤ M)
    (i j : Fin N) (n : ℕ) : x.size n (scaledShape x.side s i j f) ≤ shapeCost M n f := by
  have hp := x.hr
  have hm' : 0 ≤ M := (by positivity : 0 ≤ x.r/s).trans hm
  induction n generalizing f with
  | zero => exact h.sup _
  | succ n ih =>
    rw [size,shapeCost]
    have hN := sum_nonneg (s := univ) fun a _ ↦ shapeCost_nn (h.next a) hm' n
    refine max_le ((h.sup _).trans (le_add_of_nonneg_right (by positivity))) ?_
    refine le_trans ?_ (le_add_of_nonneg_left ((norm_nonneg _).trans (h.sup 0)))
    rw [Fintype.sum_prod_type]
    have hc (k : Fin N) (a : Three) :
        x.size n (axisD x.side (k,a) (scaledShape x.side s i j f)) ≤
        |pairSign i j k|/s * shapeCost M n (partial3 a f) := by
      rw [h.d_scaled x.hl hs hr,(x.weights_scale ((h.next a).scaled x.hl hs hr i j) _ n).1,
        Real.norm_eq_abs,abs_div,abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (ih (h.next a)) (by positivity)
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ sum_le_sum fun a _ ↦ hc k a) hp.le).trans ?_
    simp only [← mul_sum,← sum_mul,← Finset.sum_div]
    rw [← mul_assoc,mul_div_left_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pairSign_sum i j) hm
      (by positivity) zero_le_two) hN

theorem mark_shape (h : LocalShape f) (hs : 0 < s) (hr : s < x.side/2)
    (i j : Fin N) (b : Axis N) (hi : b.1 ≠ i) (hj : b.1 ≠ j) (n : ℕ) :
    x.mark b n (scaledShape x.side s i j f) = 0 := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have he (a : Axis N) : x.mark b n (axisD x.side a (scaledShape x.side s i j f)) = 0 := by
      rw [h.d_scaled x.hl hs hr,(x.weights_scale ((h.next a.2).scaled x.hl hs hr i j) _ n).2,
        ih (h.next a.2),mul_zero]
    rw [mark,h.d_scaled x.hl hs hr i j b,
      (x.weights_scale ((h.next b.2).scaled x.hl hs hr i j) _ _).1]
    simp [pairSign,hi,hj,he]

end ScalePoint

end CoulombBEC
