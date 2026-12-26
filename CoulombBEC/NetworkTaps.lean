module

public import CoulombBEC.NetworkEnergy
public import CoulombBEC.SmoothNetwork

/-!
# Reversible absorption through normalized local clouds
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}

def tapValue (r : I → J → ℝ) (h : J → ℝ) (i : I) :=
  ∑ y, r i y ^ 2 * h y

def intake (a : I → ℝ) (r : I → J → ℝ) (y : J) :=
  ∑ i, (a i * r i y)^2

def tapMatrix (a : I → ℝ) (r : I → J → ℝ) (y z : J) :=
  ∑ i, (a i * r i y)^2 * r i z ^ 2

def tapAction (a : I → ℝ) (r : I → J → ℝ) (h : J → ℝ) (y : J) :=
  ∑ i, (a i * r i y)^2 * tapValue r h i

omit [Fintype J] in
theorem intake_nn (a : I → ℝ) (r : I → J → ℝ) (y : J) : 0 ≤ intake a r y :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

omit [Fintype J] in
theorem tap_symm (a : I → ℝ) (r : I → J → ℝ) (y z : J) :
    tapMatrix a r y z = tapMatrix a r z y := by
  refine sum_congr rfl fun i _ ↦ ?_
  ring

theorem tap_total (a : I → ℝ) (r : I → J → ℝ) (h : J → ℝ) :
    ∑ y, tapAction a r h y = ∑ i, a i^2 * tapValue r h i * (∑ y, r i y^2) := by
  unfold tapAction
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  ring

theorem tap_matrix_eq (a : I → ℝ) (r : I → J → ℝ) (h : J → ℝ) (y : J) :
    ∑ z, tapMatrix a r y z * h z = tapAction a r h y := by
  simp only [tapMatrix,sum_mul]
  rw [sum_comm]
  simp only [tapAction,tapValue,mul_assoc,mul_sum]

theorem tap_marginal (a : I → ℝ) (hr : ∀ i, ∑ z, r i z^2 = 1) (y : J) :
    ∑ z, tapMatrix a r y z = intake a r y := by
  simpa [tapAction,tapValue,hr,intake] using tap_matrix_eq a r (fun _ ↦ 1) y

theorem tap_absorber (hr : ∀ i, ∑ z, r i z^2 = 1) (P : J → J → ℝ) (a : I → ℝ)
    (f h : J → ℝ) (y : J) :
    absorber (P-tapMatrix a r) (f+intake a r) h y =
      networkL P h y + f y * h y + tapAction a r h y := by
  simp only [absorber,networkL,Pi.sub_apply,Pi.add_apply,sub_mul,mul_sub,sum_sub_distrib,
    ← sum_mul,tap_marginal a hr,tap_matrix_eq]
  ring

structure TapNet (P : J → J → ℝ) (f : J → ℝ) (a : I → ℝ) (r : I → J → ℝ) : Prop where
  symm : ∀ y z, P y z = P z y
  source : ∀ y, 0 ≤ f y
  somewhere : ∃ y, 0 < f y
  active : ∃ i, 0 < a i
  mass : ∀ i, ∑ z, r i z^2 = 1
  reserve : ∀ y z, 2 * tapMatrix a r y z < P y z

namespace TapNet
variable (n : TapNet P f a r)
include n

theorem symmetric (y z : J) : (P - tapMatrix a r) y z = (P - tapMatrix a r) z y := by
  simp only [Pi.sub_apply]
  rw [n.symm y z,tap_symm a r y z]

theorem conducts : Conducting (P-tapMatrix a r) (f+intake a r) := by
  refine ⟨fun y z ↦ ?_,fun y ↦ add_nonneg (n.source y) (intake_nn a r y),?_⟩
  · have hn : 0 ≤ tapMatrix a r y z :=
      sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact sub_pos.mpr (by linarith only [hn,n.reserve y z])
  · obtain ⟨y,hy⟩ := n.somewhere
    exact ⟨y,add_pos_of_pos_of_nonneg hy (intake_nn a r y)⟩

theorem takes : ∃ y, 0 < intake a r y := by
  obtain ⟨i,hi⟩ := n.active
  by_contra! hn
  have hz : ∑ y, (a i * r i y)^2 ≤ 0 := sum_nonpos fun y _ ↦
    (single_le_sum (f:=fun j ↦ (a j * r j y)^2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans
      (hn y)
  simp only [mul_pow,← mul_sum,n.mass,mul_one] at hz
  exact (sq_pos_of_pos hi).not_ge hz

end TapNet

end CoulombBEC
