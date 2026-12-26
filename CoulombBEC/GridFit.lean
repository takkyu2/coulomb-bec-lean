module

public import CoulombBEC.GridDistance

/-!
# Selecting the real part of a translated approximation on a mesh orbit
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

variable {m : ℕ+} {p : Vec b} {δ C : ℝ}

def select (b : Box) (m : ℕ+) (p : Vec b) (X : Torus b.N) :
    Turn.Tags b.N (Cell m.val) := fun Y i ↦ -(p i (X+meshConfig Y)).re

theorem sample_square (p : Vec b) (X : Torus b.N) (hx : meshLabels m.val X = 0)
    (g : Sites b.N m → ℝ) (r : Cell m.val) (Y : Sites b.N m) (i : Fin b.N) :
    (Turn.diff g Y i r - select b m p X Y i * g Y)^2 ≤
      ‖residue b (meshLift g) (meshSite r) p i (X+meshConfig Y)‖^2 := by
  let z := residue b (meshLift g) (meshSite r) p i (X+meshConfig Y)
  have he : -z.re = Turn.diff g Y i r - select b m p X Y i * g Y := by
    simp only [z,residue,step,times,Pi.sub_apply,mesh_step,meshLabels_add,hx,zero_add,
      mesh_at g X Y hx,select]
    simp [Complex.mul_re]
    ring
  rw [← he,neg_sq]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z.re) (Complex.abs_re_le_norm z) 2

theorem sample_miss (p : Vec b) (X : Torus b.N) (hx : meshLabels m.val X = 0)
    (g : Sites b.N m → ℝ) (r : Cell m.val) :
    Turn.miss g r (select b m p X) ≤ orbit m
      (fun Z ↦ ∑ i, ‖residue b (meshLift g) (meshSite r) p i Z‖^2) X / (b.N:ℝ) := by
  rw [Turn.miss,Finset.expect_comm,orbit]
  rw [show ∀ H : Sites b.N m → ℝ, (𝔼 Y, H Y) / (b.N:ℝ) = 𝔼 Y, H Y / (b.N:ℝ)
    from fun H ↦ by simp only [expect_eq_sum_div_card,← sum_div]; ring]
  refine expect_le_expect fun Y _ ↦ ?_
  rw [expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ sample_square p X hx g r Y i)
    b.num_pos.le

end Walk

end CoulombBEC
