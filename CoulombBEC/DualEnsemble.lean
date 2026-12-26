module

public import CoulombBEC.IntegratedResidual

/-!
# Duality for positive weighted path observations
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ}

namespace Light

variable {E : ℝ} (h : j.Light E) {X : j.Path → ℝ} {a : ℝ}

def plain (h : j.Light E) : j.Tilt :=
  ⟨E,fun _ ↦ 1,fun _ ↦ zero_le_one,by simpa only [one_pow] using h.mass⟩

theorem plain_orig : h.plain.orig = E := rfl

theorem plain_eq (X : j.Path → ℝ) : j.survey h.plain X = j.average E X := by
  simp only [survey,plain,one_mul]

theorem dual_square (hn : ∀ p, 0 ≤ X p)
    (hb : ∀ D : j.Tilt, D.orig = E → j.survey D X ≤ a) :
    j.average E (fun p ↦ X p^2) ≤ a^2 := by
  by_contra! hh
  let M := j.average E (fun p ↦ X p^2)
  have hp : 0 < M := lt_of_le_of_lt (sq_nonneg _) hh
  have hs : 0 < √M := sqrt_pos_of_pos hp
  have he : j.average E (fun p ↦ ((√M)⁻¹ * X p)^2) = 1 := by
    simp only [mul_pow,avg_scale,inv_pow,sq_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  let D : j.Tilt := ⟨E,fun p ↦ (√M)⁻¹ * X p,
    fun p ↦ mul_nonneg (inv_nonneg.mpr hs.le) (hn p),he.le.trans one_le_two⟩
  have hk := hb D rfl
  simp only [survey,D,mul_assoc,← sq,avg_scale] at hk
  have hu : √M ≤ a := by
    apply le_trans _ hk
    change √M ≤ (√M)⁻¹ * M
    rw [le_inv_mul_iff₀ hs,← sq,sq_sqrt hp.le]
  exact hh.not_ge ((sqrt_le_iff).mp hu).2

end Light

end PathGrid

end CoulombBEC
