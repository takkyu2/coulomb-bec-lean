module

public import CoulombBEC.ReturningWave
public import CoulombBEC.MeanSquares

/-!
# Linear terminal flux and conditional averages
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

variable {z : j.Point} {G H : j.Tracks → ℝ}

theorem arrival_eq_flux (hu : GridEndpoint j.u) (E : ℝ) (z : j.Point) :
    j.arrival E z = j.flux E z (fun _ ↦ 1) := by
  apply mul_left_cancel₀ (hu.pos z).ne'
  rw [flux_one hu,marginal_eq,mul_comm]

theorem flux_add (j : PathGrid b τ) (E : ℝ) (z : j.Point) (G H : j.Tracks → ℝ) :
    j.flux E z (fun x ↦ G x + H x) = j.flux E z G + j.flux E z H := by
  simp only [flux,mul_add,expect_add_distrib]

theorem flux_scale (j : PathGrid b τ) (E : ℝ) (z : j.Point) (a : ℝ) (G : j.Tracks → ℝ) :
    j.flux E z (fun x ↦ a * G x) = a * j.flux E z G := by
  simp only [flux,mul_left_comm _ a,← mul_expect]

theorem flux_mean {A : Type} [Fintype A] (j : PathGrid b τ) (E : ℝ) (z : j.Point)
    (G : A → j.Tracks → ℝ) :
    j.flux E z (fun x ↦ 𝔼 i, G i x) = 𝔼 i, j.flux E z (G i) := by
  unfold flux
  simp_rw [mul_expect]
  rw [Finset.expect_comm]

theorem flux_jensen (hv : j.Valid E) (hτ : 0 < τ) (z : j.Point) (G : j.Tracks → ℝ) :
    j.flux E z G ^ 2 ≤ j.arrival E z * j.flux E z (fun x ↦ G x^2) := by
  rw [arrival_eq_flux hv.1,flux,flux,flux]
  simp only [mul_one]
  exact mean_square_le _ (fun x ↦ div_nonneg (hv.row_pos hτ z x).le (hv.1.pos z).le) G

theorem flux_cond (hv : j.Valid E) (hτ : 0 < τ) (z : j.Point) (G : j.Tracks → ℝ) :
    j.flux E z G = j.arrival E z * j.conditional E z G := by
  have hu := hv.1.pos z
  have he := arrival_positive hv hτ z
  rw [flux,conditional,marginal_eq]
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv,← expect_mul]
  field_simp

end PathGrid

end CoulombBEC
