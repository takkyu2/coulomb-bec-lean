module

public import CoulombBEC.NetworkTaps

/-!
# Exact charge balance and strict probabilities for the two kinds of motion
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {I J : Type} [Fintype I] [Fintype J] {P : J → J → ℝ}
    {a : I → ℝ} {r : I → J → ℝ} {f h g v : J → ℝ}
variable [DecidableEq J]

def nodeValue (P : J → J → ℝ) (f : J → ℝ) (a : I → ℝ) (r : I → J → ℝ) :=
  potentialSolve (P-tapMatrix a r) (f+intake a r) f

def placedMass (f h : J → ℝ) := ∑ y, f y * (1-h y)

namespace TapNet
variable (n : TapNet P f a r)
include n

theorem equation :
    absorber (P-tapMatrix a r) (f+intake a r) (nodeValue P f a r) = f :=
  n.conducts.solve _

theorem strict (y : J) : 0 < nodeValue P f a r y ∧ nodeValue P f a r y < 1 := by
  obtain ⟨z,hz⟩ := n.takes
  exact n.conducts.strict n.source (fun i ↦ le_add_of_nonneg_right (intake_nn a r i))
    n.somewhere ⟨z,lt_add_of_pos_right _ hz⟩ y

theorem tap_bounds (i : I) :
    0 < tapValue r (nodeValue P f a r) i ∧ tapValue r (nodeValue P f a r) i ≤ 1 := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < r i z ^ 2 := by
    by_contra! he
    have hs := sum_nonpos (s:=univ) (fun z _ ↦ he z)
    rw [n.mass] at hs
    norm_num at hs
  exact ⟨sum_pos' (fun y _ ↦ mul_nonneg (sq_nonneg _) (n.strict y).1.le)
    ⟨z,mem_univ z,mul_pos hz (n.strict z).1⟩,
    (sum_le_sum fun y _ ↦ mul_le_of_le_one_right (sq_nonneg _) (n.strict y).2.le).trans
      (n.mass i).le⟩

theorem outgoing : 0 < placedMass f (nodeValue P f a r) := by
  obtain ⟨z,hz⟩ := n.somewhere
  exact sum_pos' (fun y _ ↦ mul_nonneg (n.source y) (sub_nonneg.mpr (n.strict y).2.le))
    ⟨z,mem_univ z,mul_pos hz (sub_pos.mpr (n.strict z).2)⟩

theorem imbalance (y : J) :
    f y * (1 - nodeValue P f a r y) - tapAction a r (nodeValue P f a r) y =
      networkL P (nodeValue P f a r) y := by
  have he := congrFun n.equation y
  rw [tap_absorber n.mass] at he
  linarith only [he]

theorem match_mass : ∑ i, a i^2 * tapValue r (nodeValue P f a r) i =
    placedMass f (nodeValue P f a r) := by
  have he := sum_congr (show (univ : Finset J) = univ from rfl) fun y _ ↦ n.imbalance y
  simp only [sum_sub_distrib,tap_total,n.mass,mul_one,network_conserves n.symm] at he
  exact (sub_eq_zero.mp he).symm

end TapNet

end CoulombBEC
