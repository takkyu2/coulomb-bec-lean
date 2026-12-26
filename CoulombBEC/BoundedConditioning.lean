module

public import CoulombBEC.ReturningFlux

/-!
# Jensen and bounded observables under the closed endpoint law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Valid

variable (hv : j.Valid E) (hτ : 0 < τ) {G H : j.Tracks → ℝ} {z : j.Point}

include hv hτ

theorem cond_one (z : j.Point) :
    j.conditional E z (fun _ ↦ 1) = 1 := by
  rw [conditional]
  simp only [mul_one]
  exact div_self (hv.end_pos hτ z).ne'

theorem cond_const (z : j.Point) (a : ℝ) :
    j.conditional E z (fun _ ↦ a) = a := by
  rw [conditional,← expect_mul,mul_div_right_comm]
  exact (congrArg (· * a) (div_self (hv.end_pos hτ z).ne')).trans (one_mul _)

theorem cond_mono (z : j.Point) (h : ∀ x, G x ≤ H x) :
    j.conditional E z G ≤ j.conditional E z H :=
  div_le_div_of_nonneg_right (expect_le_expect fun x _ ↦
    mul_le_mul_of_nonneg_left (h x) (hv.row_pos hτ z x).le) (hv.end_pos hτ z).le

theorem cond_nn (z : j.Point) (h : ∀ x, 0 ≤ G x) : 0 ≤ j.conditional E z G :=
  (hv.cond_const hτ z 0).symm.le.trans (hv.cond_mono hτ z h)

theorem cond_le (z : j.Point) {a : ℝ} (h : ∀ x, G x ≤ a) : j.conditional E z G ≤ a :=
  (hv.cond_mono hτ z h).trans_eq (hv.cond_const hτ z a)

theorem cond_jensen (z : j.Point) (G : j.Tracks → ℝ) :
    j.conditional E z G ^ 2 ≤ j.conditional E z (fun x ↦ G x^2) := by
  have he := flux_jensen hv hτ z G
  rw [flux_cond hv hτ,flux_cond hv hτ,mul_pow,← mul_assoc,← sq] at he
  exact le_of_mul_le_mul_left he (pow_pos (arrival_positive hv hτ _) _)

theorem spread_avg (H : j.Path → ℝ) :
    (𝔼 z, j.atEnd E z * j.conditional E z (fun x ↦ H (bringHome z x))) = j.average E H := by
  rw [split_avg]
  exact expect_congr rfl fun z _ ↦ mul_div_cancel₀ _ (hv.end_pos hτ z).ne'

end Valid

end PathGrid

end CoulombBEC
