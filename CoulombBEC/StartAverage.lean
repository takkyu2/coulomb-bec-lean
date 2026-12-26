module

public import CoulombBEC.DoubleRelay

/-!
# Integrating over the common start and its permutations, without a combinatorial factor
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ e : ℝ} {j : PathGrid b τ}

def flux (j : PathGrid b τ) (e : ℝ) (o : j.Point) (G : j.Tracks → ℝ) :=
  𝔼 x, j.row e o x / j.u o * G x

theorem flux_start (hu : GridEndpoint j.u) (e : ℝ) (o : j.Point)
    (G : j.Point → j.Tracks → ℝ) :
    j.flux e o (fun x ↦ G (j.start (bringHome o x)) x) =
      𝔼 a, j.u a * 𝔼 x, j.pinnedPath e a o x * G a x := by
  simp_rw [mul_expect]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [div_mul_eq_mul_div,div_eq_iff (hu.pos o).ne',← j.pinned_average e o x (fun a ↦ G a x),
    expect_mul]
  exact expect_congr rfl (fun a _ ↦ by ring)

def reindex (j : PathGrid b τ) (σ : Equiv.Perm (Fin b.N)) : Equiv.Perm j.Point where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem flux_symm (hu : GridEndpoint j.u) (e : ℝ) (o : j.Point)
    (σ : Equiv.Perm (Fin b.N)) (G : j.Tracks → ℝ) :
    (𝔼 a, j.u a * 𝔼 x, G x * j.pinnedPath e (a ∘ σ) o x) = j.flux e o G := by
  rw [flux_start hu e o (fun _ x ↦ G x)]
  refine Fintype.expect_equiv (j.reindex σ) _ _ fun a ↦ ?_
  change _ = j.u (a ∘ σ) * 𝔼 x, j.pinnedPath e (a ∘ σ) o x * G x
  simp only [hu.symmetric,mul_comm (G _)]

theorem flux_layout (hu : GridEndpoint j.u) (e : ℝ) (o : j.Point)
    (σ : Equiv.Perm (Fin b.N)) (G : j.Tracks → ℝ) (D : j.Point → j.Layout)
    (I : Finset (Fin b.N)) (R : Fin b.N → ℝ)
    (hs : ∀ a, (D a).initial = a ∘ σ) (ht : ∀ a, (D a).terminal = o)
    (hr : ∀ a, (D a).radius = R) :
    (𝔼 a, j.u a * 𝔼 x, G x * (D a).withPins e I x) =
      j.flux e o (fun x ↦ G x * j.bundle I R x) := by
  rw [← flux_symm hu e o σ]
  simp only [Layout.withPins,hs,ht,hr]
  apply expect_congr rfl
  intro a _
  congr 1
  exact expect_congr rfl (fun x _ ↦ by ring)

theorem flux_mono (h : j.Valid e) (hτ : 0 < τ) {o : j.Point} {G H : j.Tracks → ℝ}
    (hg : ∀ x, G x ≤ H x) : j.flux e o G ≤ j.flux e o H :=
  expect_le_expect fun x _ ↦ mul_le_mul_of_nonneg_left (hg x)
    (div_nonneg (h.row_pos hτ ..).le (h.1.pos _).le)

theorem flux_one (h : GridEndpoint j.u) (e : ℝ) (o : j.Point) :
    j.u o * j.flux e o (fun _ ↦ 1) = j.atEnd e o := by
  rw [flux,mul_expect]
  exact expect_congr rfl fun x _ ↦ by rw [mul_one,mul_div_cancel₀ _ (h.pos o).ne']

end PathGrid

end CoulombBEC
