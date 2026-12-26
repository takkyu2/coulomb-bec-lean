module

public import CoulombBEC.TemporalMoment

/-!
# Exponential control of the integrated density and field variations
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] [Nonempty Q] {b : Box} {τ L A : ℝ}
    {F : FieldFn b.N} {f : Amp b.N} {z : Q → Site} {t : Finset Space}

def PathGrid.travelLoad (j : PathGrid b τ) (t : Finset Space) (x : Site)
    (w : Fin j.n → ℝ) (y : j.Path) :=
  ∑ k : Fin j.n, w k * j.probeLoad t x k.castSucc.succ y

theorem PathGrid.travel_nn (j : PathGrid b τ) (t : Finset Space) (x : Site)
    {w : Fin j.n → ℝ} (hw : ∀ k, 0 ≤ w k) (y : j.Path) : 0 ≤ j.travelLoad t x w y :=
  sum_nonneg fun k _ ↦ mul_nonneg (hw k) (add_nonneg (localDensity_nn ..) (probeChange_nn ..))

theorem temporalFee_pos (p : Pricing) (t : Finset Space) (L : ℝ) (ha : 0 ≤ A) :
    0 < temporalFee p t L A := by
  have := pilePrice_pos p L
  unfold temporalFee
  positivity

theorem Ground.field_time (h : Ground b f) (hF : RealWave F f)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hz : ApartSites b.side z)
    (ha : AreaCount b.side L z) (hn : ProbeNet t) (hA : 0 ≤ A) (hd' : 2*A ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ w : Fin j.n → ℝ, (∀ k, 0 ≤ w k) →
      (∑ k, w k) ≤ 1 →
      j.average (form b.side f) (fun y ↦ exp (A * ∑ q, j.travelLoad t (z q) w y)) ≤
        exp ((temporalFee p t L A + 2) * Fintype.card Q) := by
  let E := form b.side f
  filter_upwards [h.temporal_moment hF p hl hd hz ha hn hA hd' hτ ht,grid_ready b τ E F,
    (grid_total b E F hτ ht).eventually_le_const one_lt_two] with j hj he hm w hw hu
  let G := fun (k : Fin j.n) (y : j.Path) ↦ A * ∑ q, j.probeLoad t (z q) k.castSucc.succ y
  have hs (y : j.Path) :
      A * ∑ q, j.travelLoad t (z q) w y = ∑ i, w i * G i y := by
    unfold PathGrid.travelLoad G
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum,mul_left_comm]
  simp_rw [hs]
  let K := temporalFee p t L A
  let k : ℝ := Fintype.card Q
  have hk : 1 ≤ k := by unfold k; exact_mod_cast Fintype.card_pos (α:=Q)
  refine (he.1.1.subaverage hτ hw hu (G:=G) (exp_pos (K*k)).le
    (fun i ↦ hj _)).trans ?_
  have h₀ : j.average E (fun _ ↦ 1) ≤ 2 := by simpa [PathGrid.average] using hm
  have hk' := one_le_exp (mul_nonneg (temporalFee_pos p t L hA).le (zero_le_one.trans hk))
  have h₁ : 3 ≤ exp (2*k) := by linarith only [hk,add_one_le_exp (2*k)]
  change _ + exp (K*k) ≤ exp ((K+2)*k)
  rw [add_mul,exp_add]
  linarith only [h₀,hk',mul_le_mul_of_nonneg_left h₁ (exp_pos (K*k)).le]

end CoulombBEC
