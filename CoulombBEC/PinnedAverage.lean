module

public import CoulombBEC.PinningCost
public import CoulombBEC.OrderedSteps

/-!
# Pinned costs of nonnegative functions of at most half the increments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B : ℝ} {m : ℕ+} {T n : ℕ}

theorem Resolved.mass_low (h : Resolved ℓ s m T) (hl : 0 < ℓ) (hs : 0 < s) (hn : n ≤ T) :
    1/2 ≤ stepMass ℓ s m ^ n := by
  have hp : 0 ≤ stepMass ℓ s m :=
    Finset.expect_nonneg fun _ _ ↦ (siteHeat_pos hl hs _).le
  rcases le_total (stepMass ℓ s m) 1 with ha|ha
  · exact h.big.trans (pow_le_pow_of_le_one hp ha hn)
  · exact (show (1:ℝ)/2 ≤ 1 by norm_num).trans (one_le_pow₀ ha)

def pinFactor (B τ : ℝ) := 2 * (bridgePrice * exp (pinPrice B τ))

theorem pinFactor_pos (B τ : ℝ) : 0 < pinFactor B τ :=
  mul_pos zero_lt_two (mul_pos bridgePrice_pos (exp_pos _))

theorem Resolved.pinned_avg (h : Resolved ℓ s m T) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : T*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1) {y : Cell m.val} (hy : siteRadius ℓ (meshSite y) ≤ B/128)
    {r : Finset (Fin T)} (hr : 2*r.card ≤ T)
    {H : (Fin T → Cell m.val) → ℝ} (hh : AtSteps r H) (hn : ∀ x, 0 ≤ H x) :
    stepAvg (gridHeat ℓ s m) (fun x ↦ H x * atom (y - ∑ i, x i)) ≤
      stepAvg (gridHeat ℓ s m) H * (pinFactor B τ * walkHeat ℓ s m T y) := by
  have hl' := zero_lt_one.trans_le hl
  have hp := walkHeat_nn hl' hs m T y
  have hh' : AtSteps r H := hh
  have he := step_segment (p:=gridHeat ℓ s m) (fun a ↦ (gridHeat_pos hl' hs m a).le)
    (subset_univ r) hh' hn (G:=fun z ↦ atom (y-z)) (c:=pinFactor B τ * walkHeat ℓ s m T y)
  apply he
  intro x
  simp only [← sub_sub,card_univ,Fintype.card_fin,atom_pick]
  refine (h.pin hl hs ht hτ hu hy (Nat.sub_le ..) (by omega) (y-x)).trans ?_
  have hb : 1/2 ≤ (𝔼 a, gridHeat ℓ s m a)^(T-r.card) := h.mass_low hl' hs (Nat.sub_le ..)
  have hv := pinFactor_pos B τ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (mul_nonneg hv.le hp))
  unfold pinFactor
  exact le_of_eq (by ring)

end CoulombBEC
