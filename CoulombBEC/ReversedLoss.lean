module

public import CoulombBEC.ChangingEndpoints
public import CoulombBEC.AuxiliaryCeiling

/-!
# The reverse transfer error as a vector on the space of final configurations
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

variable {g : Gate} {n m : ℕ} [NeZero n] [NeZero m] {f : Amp b.N}

def transported (j : PathGrid b τ) (E : ℝ) (G : j.Path → ℝ) (z : j.Point) :=
  j.flux E z fun x ↦ G (bringHome z x)

theorem transport_bound {K δ : ℝ} (hτ : 0 < τ) (ht : τ ≤ 1) (hδ : 0 < δ) :
    ∀ᶠ j in refinements b τ E F, ∀ G : j.Path → ℝ, (∀ p, 0 ≤ G p) → (∀ p, G p ≤ K) →
      j.average E (fun p ↦ G p^2) ≤ δ^2 → rms (j.transported E G) ≤ 2*δ := by
  filter_upwards [grid_ready b τ E F,arrival_change hτ ht (K^2) (pow_pos hδ 2)]
    with j hj he G hn hu hm
  have hv := hj.1.1
  let H := fun z ↦ j.conditional E z fun x ↦ G (bringHome z x)^2
  have hh := he H (fun z ↦ hv.cond_nn hτ z fun _ ↦ sq_nonneg _)
    (fun z ↦ hv.cond_le hτ z fun x ↦ pow_le_pow_left₀ (hn _) (hu _) _)
  have hx : (𝔼 z, j.atEnd E z * H z) ≤ δ^2 :=
    (hv.spread_avg hτ (fun p ↦ G p^2)).le.trans hm
  apply rms_of_square (by positivity)
  apply le_trans _ (hh.trans (show 2*(𝔼 z, j.atEnd E z * H z) + δ^2 ≤ (2*δ)^2 by
    linarith only [hx,sq_nonneg δ]))
  apply expect_le_expect
  intro z _
  rw [transported,flux_cond hv hτ,mul_pow]
  exact mul_le_mul_of_nonneg_left (hv.cond_jensen hτ _ _) (sq_nonneg _)

theorem transported_pair (h : Ground b f) (hf : RealWave F f)
    (hg : g.Calibrated b τ n) (C : Corridor g b n m) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ same : Prop,
      rms (j.transported (form b.side f) (C.overrun same)) ≤ 2*C.residual τ same := by
  have hh (same : Prop) := transport_bound (E:=form b.side f) (F:=F) (K:=C.meshLimit τ)
    hg.time hg.short (C.residual_pos τ same)
  filter_upwards [h.overrun_square hf hg C,hh True,hh False] with j hj hy hn same
  have he : same = True ∨ same = False := by by_cases hs : same <;> simp [hs]
  rcases he with rfl | rfl
  · exact hy _ (C.overrun_nn _ hg.time) (C.overrun_ceiling hg _) (hj _)
  exact hn _ (C.overrun_nn _ hg.time) (C.overrun_ceiling hg _) (hj _)

end PathGrid

end CoulombBEC
