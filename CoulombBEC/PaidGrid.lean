module

public import CoulombBEC.TagPayment
public import CoulombBEC.FaceRecovery
public import CoulombBEC.LandingSymmetries

/-!
# Joint payment of the marked errors in a covering region
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Turn

structure Paid (j : PathGrid b τ) (E U M : ℝ) : Prop where
  budget : ShortBudget j E
  payments : ∀ w : j.Vertex → ℝ, (∀ x, 0 ≤ w x) → (∀ x, w x ≤ U) → (𝔼 x, w x) ≤ M →
    ∀ R : j.Point → Prop, invoice w (Turn.restrict R (j.arrival E)) (j.tagCost E) ≤
      fee M*τ / b.density

theorem paid_grid {f : Amp b.N} (h : Ground b f) (hF : RealWave F f) (hl : 1 < b.side/2)
    (hd : 1 ≤ b.density) (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (U M : ℝ) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.Paid (form b.side f) U M := by
  filter_upwards [h.short_budget hF hl hd hτ ht hu,tag_paid hτ ht U M] with j hb hp
  exact ⟨hb,hp hb⟩

variable {U M L e : ℝ} {R : j.Point → Prop} {S : j.Vertex → Prop} {u v : j.Vertex → ℝ}

theorem Paid.bill (h : j.Paid E U M) (p : Panel R u v (j.arrival E) M L e) :
    Turn.Bill R u v M (Turn.restrict R (j.arrival E)) (j.labelMean E)
      (j.labelPair E) (j.tagCost E) :=
  ⟨p.clamp,p.normU,p.normV,Turn.restricted R (j.arrival E),fun Y ↦ (h.budget.2.2.2 Y).2.1,
    fun Y ↦ (h.budget.2.2.2 Y).2.2.1,fun Y ↦ (h.budget.2.2.2 Y).2.2.2.1⟩

theorem Paid.deposit (h : j.Paid E U M) (hv : j.Valid E) (hτ : 0 < τ)
    (hs : rms (j.arrival E) ≤ 2) (p : Panel R u v (j.arrival E) M L e)
    (hc : Cover R u S U M) (hw : (𝔼 x, roof S U x) ≤ M) :
    deposited u (Turn.restrict R (j.arrival E)) (j.labelPair E) ≤
      M*(32*(U/b.N) + 2*(fee M*τ / b.density)) := by
  have he := h.payments _ (roof_nn S hc.positive) (roof_le S hc.positive) hw R
  have hm := p.clamp.positive
  exact (deposit_le (Turn.restricted R (j.arrival E)) ((square_upper ((rms_restrict R _).trans hs)).trans_eq (by norm_num))
    (div_nonneg hc.positive (by positivity)) hm
    (tagged_table hv hτ h.budget hc p.clamp.start)).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left he zero_le_two)) hm)

end PathGrid

end CoulombBEC
