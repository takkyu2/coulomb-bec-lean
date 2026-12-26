module

public import CoulombBEC.MomentumWeights

/-!
# Three-index estimates for a field with one prescribed derivative at a time
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {x : ScalePoint N} {V : VectorWave N} {u : Axis N → ℝ}

structure VectorWeights (x : ScalePoint N) (V : VectorWave N) (u : Axis N → ℝ) : Prop where
  smooth : ∀ a, BoxSmooth x.side (V a)
  val : ∀ a, x.size 4 (V a) ≤ u a * x.r^2
  mark : ∀ b, ∑ a, x.mark b 4 (V a) ≤ u b * x.r^2

def dyadWeight (x : ScalePoint N) (V : VectorWave N) (a c k : Axis N) :=
  x.size 1 (pD x.side k (pD x.side c (V a)))

def strainWeight (x : ScalePoint N) (V : VectorWave N) (a c k : Axis N) :=
  dyadWeight x V a c k + dyadWeight x V c a k + dyadWeight x V c k a

namespace VectorWeights
variable (h : VectorWeights x V u)
include h

theorem nn (a) : 0 ≤ u a := nonneg_of_mul_nonneg_left ((x.size_nn _ _).trans (h.val a))
  (sq_pos_of_pos x.hr)

theorem value (a) : ‖V a x.pos‖ ≤ u a * x.r^2 := (x.val_le _ _).trans (h.val a)

theorem first_row (a) : ∑ c, ‖pD x.side c (V a) x.pos‖ ≤ u a * x.r := by
  refine (x.psum (h.smooth a) 0).trans ?_
  rw [div_le_iff₀ x.hr,mul_assoc,← sq]
  exact (x.size_le (by decide : 1 ≤ 4) _).trans (h.val a)

theorem first_col (c) : ∑ a, ‖pD x.side c (V a) x.pos‖ ≤ u c * x.r := by
  refine (sum_le_sum (s := univ) fun a _ ↦ x.pmark (h.smooth a) c 0).trans ?_
  rw [← sum_div,div_le_iff₀ x.hr,mul_assoc,← sq]
  exact (sum_le_sum fun _ _ ↦ x.mark_le_mark c (by decide : 1 ≤ 4) _).trans (h.mark c)

theorem margins : TensorMargins (dyadWeight x V) u := by
  have hr := sq_pos_of_pos x.hr
  refine ⟨fun _ _ _ ↦ x.size_nn _ _,fun a ↦ ?_,fun c ↦ ?_,fun k ↦ ?_⟩
  · exact (x.pp_sum (h.smooth a) 1).trans ((div_le_iff₀ hr).mpr
      ((x.size_step 3 _).trans (h.val a)))
  · refine (sum_le_sum (s := univ) fun a _ ↦ x.pp_left (h.smooth a) c 1).trans ?_
    rw [← sum_div,div_le_iff₀ hr]
    exact (sum_le_sum fun _ _ ↦ x.mark_step c 3 _).trans (h.mark c)
  refine (sum_le_sum (s := univ) fun a _ ↦ x.pp_right (h.smooth a) k 1).trans ?_
  rw [← sum_div,div_le_iff₀ hr]
  exact (sum_le_sum fun _ _ ↦ x.mark_step k 3 _).trans (h.mark k)

theorem strain : TensorMargins (strainWeight x V) (fun a ↦ 3*u a) := by
  simp_rw [show ∀ a, 3*u a = u a + u a + u a from fun a ↦ by ring]
  exact (h.margins.add h.margins.swap12).add h.margins.rotate

theorem curvature (a c k : Axis N) :
    ‖pD x.side k (pD x.side k (pD x.side c (V a))) x.pos‖ ≤ dyadWeight x V a c k / x.r :=
  x.psize (((h.smooth a).p c).p k) k 0

end VectorWeights

end CoulombBEC
