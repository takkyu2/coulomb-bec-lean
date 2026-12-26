module

public import CoulombBEC.ShortMean

/-!
# Localized first and second moment bounds for the actual short-track test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {f : Amp b.N} {F : FieldFn b.N} {τ E : ℝ}

def ShortBudget (j : PathGrid b τ) (E : ℝ) : Prop :=
  1/2 ≤ j.shortMean ∧ j.shortMean ≤ 1 ∧
  (∀ w : j.Vertex → ℝ, (∀ a, 0 ≤ w a) →
    (𝔼 z, j.atEnd E z * ∑ i, w (z i) * j.charge E j.centeredTag z i) ≤
      entropyPrice * τ * (b.volume * 𝔼 a, w a)) ∧
  ∀ z : j.Point, 0 < j.atEnd E z ∧
    (∀ i, 0 ≤ j.charge E j.centeredTag z i) ∧
    (∀ i, (j.conditional E z (fun x ↦ j.centeredTag (x i)))^2 ≤ j.charge E j.centeredTag z i) ∧
    (∀ i k, i ≠ k → (j.conditional E z (fun x ↦ j.centeredTag (x i)*j.centeredTag (x k)))^2 ≤
        j.charge E j.centeredTag z i + j.charge E j.centeredTag z k) ∧
    ∀ t : Finset (Fin b.N), j.conditional E z (fun x ↦ (∑ i ∈ t, j.centeredTag (x i))^2) ≤
      (t.card:ℝ) * (8 + 2 * ∑ i ∈ t, j.charge E j.centeredTag z i)

theorem Ground.short_budget (h : Ground b f) (hF : RealWave F f) (hl : 1 < b.side/2)
    (hd : 1 ≤ b.density) (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ShortBudget j (form b.side f) := by
  let E := form b.side f
  filter_upwards [grid_ready b τ E F,resolve_grid b E F hτ,h.local_expense hF hl hd hτ ht]
    with j hj ha hw
  have hv := hj.1.1
  have hb := j.centered_bound hτ
  refine ⟨j.shortMean_large hτ hu ha,(j.shortMean_mem hτ).2,?_,fun z ↦
    ⟨hv.end_pos hτ z,hv.charge_nn hτ _ z,hv.single_error hτ _ z,
      fun _ _ hik ↦ hv.double_error hτ hb z hik,hv.combined_error hτ hb z⟩⟩
  intro w hn
  refine le_trans ?_ (hw _ hb (j.centered_zero hτ) w hn)
  refine expect_le_expect fun z _ ↦ le_of_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [mul_left_comm,PathGrid.charge,mul_div_cancel₀ _ (hv.end_pos hτ z).ne']

end CoulombBEC
