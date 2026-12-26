module

public import CoulombBEC.TransferBill

/-!
# Two applications of weighted Cauchy on the stable population sector
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {c : Tags N A} {a : Twins N A} {f : Family N A → ℝ}

theorem Cut.cauchy (h : Cut R u v M) (Y : Family N A) (z : Move N A → ℝ)
    (hz : ¬ R Y → (𝔼 p, toll u v Y p * z p) = 0) :
    (𝔼 p, toll u v Y p * z p)^2 ≤ M * (𝔼 p, toll u v Y p * (z p)^2) := by
  have hn := Finset.expect_nonneg (s:=univ) fun p _ ↦ mul_nonneg (toll_nn h.start h.finish Y p)
    (sq_nonneg (z p))
  by_cases hy : R Y
  · apply (mean_square_le _ (toll_nn h.start h.finish Y) z).trans
    apply mul_le_mul_of_nonneg_right _ hn
    change total (toll u v) Y ≤ M
    rw [total_toll]
    exact (mul_le_of_le_one_right (crowd_nn h.finish Y) h.source).trans (h.cap₂ Y hy)
  rw [hz hy,zero_pow (by decide : 2 ≠ 0)]
  exact mul_nonneg h.positive hn

theorem single_norm (h : Cut R u v M) (hf : Lives R f) (c : Tags N A) :
    square (single u v (mark f c)) ≤
      M * edge u v (fun Y p ↦ (mark f c (change Y p) p.1)^2) := by
  rw [square_eq,edge,mul_expect]
  exact expect_le_expect fun Y _ ↦ h.cauchy Y (fun p ↦ mark f c (change Y p) p.1)
    (hf.marked h.stable c Y)

theorem double_chain {u v : A → ℝ} (h : ∀ x, u x*v x = 0)
    (a : Twins N A) (Y : Family N A) :
    double u v a Y = 𝔼 p, toll u v Y p * (𝔼 q, toll u v (change Y p) q *
      a (change (change Y p) q) p.1 q.1) := by
  simp only [double,mul_expect]
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun q _ ↦ ?_
  rw [← mul_assoc (toll u v Y p) (toll u v (change Y p) q),toll_chain h,
    mul_assoc (_ * _) (flag _)]

theorem Lives.twins (hf : Lives R f) (h : Preserves R (toll u v)) (hd : ∀ x, u x*v x = 0)
    (a : Twins N A) : Lives R (double u v (marks f a)) := by
  have he := h.twice_eq hd a f
  rw [hf.same] at he
  exact he ▸ restricted R _

end Turn

end CoulombBEC
