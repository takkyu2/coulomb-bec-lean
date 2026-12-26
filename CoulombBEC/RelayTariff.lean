module

public import CoulombBEC.SixClearances

/-!
# Combining four local field charges without counting the length of the chains
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

variable {X : j.Pairing} {l : Fin b.N → ℕ}

namespace Pairing

variable {F : Finset Space} {r : j.Path} {R : ℝ}

def tariff (X : j.Pairing) (F : Finset Space) (R : ℝ) (r : j.Path) (i : Fin b.N) :=
  (X.first.allow F R r i + X.second.allow F R r i) +
    (X.proposal.allow F R r i + X.reverse.allow F R r i)

theorem allowed_one (hτ : 0 < τ) (hr : 1 ≤ R) (D : j.Layout) (F : Finset Space)
    (r : j.Path) (i : Fin b.N) : 1 ≤ D.allow F R r i :=
  one_le_mul_of_one_le_of_one_le hr (le_add_of_nonneg_right (j.burden_nn hτ F _ r))

theorem dominated (hτ : 0 < τ) (hr : 1 ≤ R) (X : j.Pairing) (F : Finset Space)
    (r : j.Path) (i : Fin b.N) :
    1 ≤ X.tariff F R r i ∧ X.first.allow F R r i ≤ X.tariff F R r i ∧
    X.second.allow F R r i ≤ X.tariff F R r i ∧ X.proposal.allow F R r i ≤ X.tariff F R r i ∧
    X.reverse.allow F R r i ≤ X.tariff F R r i := by
  unfold tariff
  have he (D : j.Layout) := allowed_one hτ hr D F r i
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [he X.first,he X.second,he X.proposal,he X.reverse]

def relayConstant (D T : ℝ) :=
  6*(lineCost D T + ambientCost T (2*tubeSum D) + 2*degreeCost T (2*tubeSum D))

theorem relayConstant_pos (hd : 1 ≤ D) (ht : 1 ≤ T) : 0 < relayConstant D T := by
  have h₀ := zero_lt_one.trans_le ht
  have h₁ := lineCost_pos hd h₀
  have h₂ := tubeSum_ge hd
  have h₃ := ambientCost_pos h₀ (show 0 ≤ 2*tubeSum D by positivity)
  have h₄ := degreeCost_nn T (show 0 ≤ 2*tubeSum D by positivity)
  unfold relayConstant
  positivity

theorem cap_mono {V : Fin b.N → ℝ} (ht : 1 ≤ T) (hc : ∀ i, C i ≤ V i) :
    X.localCap P Q l T C ≤ X.localCap P Q l T V := by
  have hd := tubeSum_ge P.pace
  exact div_le_div_of_nonneg_right (clearCap_mono P.pace (zero_lt_one.trans_le ht)
    (by positivity) le_rfl le_rfl (sum_le_sum fun i _ ↦ hc i)) b.density_pos.le

theorem cap_collapse (ht : 1 ≤ T) (hc : ∀ i, 1 ≤ C i) :
    6 * X.localCap P Q l T C ≤ relayConstant D T / b.density *
      (P.score Q + ∑ i ∈ X.strip P Q l (widthNear D T), C i) := by
  have h₀ := zero_lt_one.trans_le ht
  have hd := P.pace
  have hh := tubeSum_ge hd
  let s := X.strip P Q l (widthCut D T)
  let v := X.strip P Q l (widthNear D T)
  have he : (s.card:ℝ) ≤ ∑ i ∈ v, C i := by
    have hv : s ⊆ v := strip_mono (cut_near hd h₀)
    simpa using (sum_le_sum (s:=s) (f:=fun _ ↦ (1:ℝ)) (g:=C)
      (fun i _ ↦ hc i)).trans (sum_le_sum_of_subset_of_nonneg hv
        (fun i _ _ ↦ zero_le_one.trans (hc i)))
  have ha : 0 ≤ 2*tubeSum D := by positivity
  have hb := ambientCost_pos h₀ ha
  have hf := degreeCost_nn T ha
  have hp := P.score_pos Q
  have hu := (Nat.cast_nonneg _).trans he
  rw [localCap,← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ b.density_pos.le
  unfold clearCap relayConstant
  unfold s at he
  unfold v at he hu
  linarith only [mul_le_mul_of_nonneg_left he hb.le,mul_pos hb hp,mul_nonneg hf hp.le,
    mul_nonneg (lineCost_pos hd h₀).le hu]

end Pairing

end PathGrid

end CoulombBEC
