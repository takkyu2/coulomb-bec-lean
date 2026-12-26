module

public import CoulombBEC.Separation

/-!
# Bounds for the sum over all other particles and the marked part
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}

namespace ScalePoint
variable (x : ScalePoint N) (h : Isolated x.side σ i j x.pos) (hr : x.r = sep x.side i j x.pos)
theorem mark_mono {s : ℝ} (hs : 0 < s) (he : x.r ≤ s) (b : Axis N) (n : ℕ)
    (F : Torus N → ℝ) : x.mark b n F ≤ (x.atRadius hs).mark b n F := by
  induction n generalizing F with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mark,mark]
    exact max_le_max (mul_le_mul he (x.size_radius hs he _ _) (x.size_nn _ _) hs.le)
      (mul_le_mul he (sum_le_sum fun _ _ ↦ ih _) (sum_nonneg fun _ _ ↦ x.mark_nn _ _ _) hs.le)

include h hr

theorem repel_size (hk : k ∈ spectators i j) (n : ℕ) :
    x.size n (repel x.side σ i k) ≤ inverseBudget n / sep x.side i k x.pos^4 := by
  have ht := h.distant hk
  have hs := h.off_core hk
  have hs' : 0 < sep x.side i k x.pos := by linarith [h.hs]
  have hm := (x.atRadius hs').inverse_weights (i := i) (k := k) rfl h.hs hs n
  exact (x.size_radius hs' (by linarith [h.pos]) n _).trans hm.1

theorem repel_mark (hk : k ∈ spectators i j) (b : Axis N) (hi : b.1 ≠ i) (n : ℕ) :
    x.mark b n (repel x.side σ i k) ≤
      if b.1 = k then inverseBudget n * x.r / sep x.side i k x.pos^5 else 0 := by
  have ht := h.distant hk
  have hs := h.off_core hk
  have hs' : 0 < sep x.side i k x.pos := by linarith [h.hs]
  have hm := (x.atRadius hs').inverse_weights (i := i) (k := k) rfl h.hs hs n
  have he : x.r ≤ sep x.side i k x.pos := by linarith [h.pos]
  split_ifs with hj
  · refine (x.mark_radius hs' he b n _).trans ((mul_le_mul_of_nonneg_left hm.1
      (div_nonneg x.hr.le hs'.le)).trans_eq ?_)
    simp only [atRadius]
    field_simp
  exact (x.mark_mono hs' he b n _).trans_eq (hm.2 b hi hj)

theorem surround_size (n : ℕ) :
    x.size n (surround x.side σ i j) ≤ inverseBudget n / x.r^4 := by
  have hh := x.hr
  refine (x.weights_sum (s := spectators i j)
    (fun k _ ↦ repel_smooth x.hl h.hs i k) n).1.trans
    ((sum_le_sum fun k hk ↦ x.repel_size h hr hk n).trans ?_)
  rw [le_div_iff₀ (by positivity),sum_mul,hr]
  refine le_trans ?_ (mul_le_of_le_one_right (inverseBudget_nn n) h.sum_ratios)
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun k _ ↦ by rw [div_pow]; ring)

theorem surround_mark (b : Axis N) (hi : b.1 ≠ i) (hj : b.1 ≠ j) (n : ℕ) :
    x.mark b n (surround x.side σ i j) ≤ inverseBudget n * x.r / sep x.side i b.1 x.pos^5 := by
  refine (x.weights_sum (s := spectators i j)
    (fun k _ ↦ repel_smooth x.hl h.hs i k) n).2 b |>.trans
    ((sum_le_sum fun k hk ↦ x.repel_mark h hr hk b hi n).trans_eq ?_)
  simp [hi,hj]

end ScalePoint

end CoulombBEC
