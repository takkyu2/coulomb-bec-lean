module

public import CoulombBEC.TrailEnergy
public import CoulombBEC.MarkedBound

/-!
# The second correction paired with the wave: diagonal term and motion error
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {c d : Tags N A} {a : Twins N A} {f : Family N A → ℝ}

def deposited (u : A → ℝ) (f : Family N A → ℝ) (a : Twins N A) :=
  𝔼 Y, f Y^2 * table u a Y

theorem double_bracket (h : ∀ x, u x*v x = 0) (f : Family N A → ℝ) (a : Twins N A) :
    bracket f (double u v (marks f a)) = trail u v (fun Y p q ↦
      f Y * marks f a (change (change Y p) q) p.1 q.1) := by
  simp only [bracket,double_chain h,trail,mul_expect]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring

theorem Bill.deposit (B : Bill R u v M f c a d) :
    trail u v (fun Y p q ↦ f (change (change Y p) q) *
      marks f a (change (change Y p) q) p.1 q.1) = deposited u f a := by
  rw [trail_rev]
  simp only [swapped,marks,← mul_assoc,← sq]
  change trail v u (fun Y p q ↦ f Y^2 * a Y q.1 p.1) = _
  rw [trail_labels B.right B.clamp.disjoint (fun Y i k ↦ f Y^2 * a Y i k)]
  exact expect_congr rfl fun Y _ ↦ table_pull u a Y _

theorem product_upper (x y z : ℝ) {ε : ℝ} (h : 0 < ε) :
    x*z ≤ y*z + (ε * (x-y)^2 + ε⁻¹*z^2) := by
  apply (mul_le_mul_iff_right₀ h).mp
  rw [mul_add,mul_add,mul_inv_cancel_left₀ h.ne']
  linarith only [sq_nonneg (ε*(x-y)-z),sq_nonneg (ε*(x-y)),sq_nonneg z]

theorem trail_add (u v : A → ℝ) (G H : Trail N A) :
    trail u v (fun Y p q ↦ G Y p q + H Y p q) = trail u v G + trail u v H := by
  simpa only [one_mul] using trail_linear u v G H 1 1

theorem Bill.pair_bound (B : Bill R u v M f c a d) {ε : ℝ} (h : 0 < ε) :
    bracket f (double u v (marks f a)) ≤ deposited u f a +
      (ε * (4*M*jump u v f) + ε⁻¹ * (2*M*invoice u f d)) := by
  rw [double_bracket B.clamp.disjoint,← B.deposit]
  apply le_trans (trail_mono B.clamp.start B.clamp.finish (fun Y p q ↦
    product_upper (f Y) (f (change (change Y p) q))
      (marks f a (change (change Y p) q) p.1 q.1) h))
  rw [trail_add,trail_linear]
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (B.clamp.toCut.jump_twice B.supported) h.le)
    (mul_le_mul_of_nonneg_left B.double_cost (inv_nonneg.mpr h.le)))

end Turn

end CoulombBEC
