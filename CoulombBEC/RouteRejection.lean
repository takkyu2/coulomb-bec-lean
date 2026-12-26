module

public import CoulombBEC.AcceptedRoute

/-!
# Uniform exclusion of endpoint failures and detours reaching a forbidden height
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {n m : ℕ} [NeZero n] {b : Box} {τ e : ℝ} {j : PathGrid b τ}
    {g : Gate} {f : Amp b.N} {F : FieldFn b.N}

theorem PathGrid.Valid.or_le (h : j.Valid e) (hτ : 0 < τ) (P Q : j.Path → Prop) :
    j.chance e (fun y ↦ P y ∨ Q y) ≤ j.chance e P + j.chance e Q := by
  unfold chance
  rw [← j.avg_add]
  apply h.mono hτ
  intro y
  by_cases hp : P y
  · rw [flag_yes (Or.inl hp : P y ∨ Q y),flag_yes hp]
    exact le_add_of_nonneg_right (flag_nn _)
  simp only [hp,false_or,flag_no (not_false),zero_add,le_refl]

theorem Gate.one_site (h : Ground b f) (hF : RealWave F f)
    (hl : 3*g.radius < b.side/2) (hd : g.density ≤ b.density)
    (hL : 1 ≤ g.L) (hτ : 0 < τ) (ht : τ ≤ g.horizon) (z : Site) :
    ∀ᶠ j in refinements b τ (form b.side f) F,
      j.chance (form b.side f) (g.blocked j z) ≤ exp (-(g.rate*b.density)) := by
  let w : Unit → Site := fun _ ↦ z
  have ha : AreaCount b.side g.L w := by
    refine ⟨hL,fun x r hr ↦ ?_⟩
    refine le_trans ?_ (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hr))
    simp only [Fintype.sum_unique,reached]
    split <;> norm_num
  have hp : WideSites b.side g.R w := fun _ _ hh ↦ False.elim (hh (Subsingleton.elim ..))
  simpa only [w,forall_const,Fintype.card_unit,Nat.cast_one,mul_one] using
    g.simultaneous h hF hl hd hp ha hτ ht

namespace Lane

def reject (L : Lane n m) (g : Gate) (j : PathGrid b τ) (r : j.Path) :=
  g.blocked j (meshSite L.entry) r ∨ g.blocked j (meshSite L.exitCell) r ∨
    ∃ i, ((screen fun _ ↦ L).real g j).exceptional (Detour.threshold n m) r i

theorem rejection (L : Lane n m) (h : Ground b f) (hF : RealWave F f)
    (hl : 3*g.radius < b.side/2) (hd : g.density ≤ b.density)
    (hL : 50 ≤ g.L) (hs : 2*g.radius < b.side/n)
    (hτ : 0 < τ) (ht : τ ≤ g.horizon) (hc : 16 ≤ g.rate*b.density) :
    ∀ᶠ j in refinements b τ (form b.side f) F,
      j.chance (form b.side f) (L.reject g j) ≤ 8 * exp (-(g.rate*b.density/2)) := by
  have hL' : 1 ≤ g.L := by linarith
  have hb := (sparse (fun _ ↦ L) hL hs).rare h hF hl hd hτ ht
  filter_upwards [hb,Gate.one_site h hF hl hd hL' hτ ht (meshSite L.entry),
    Gate.one_site h hF hl hd hL' hτ ht (meshSite L.exitCell),
    grid_ready b τ (form b.side f) F] with j hj h₀ h₁ hv
  have hr := hj.rejection hv.1.1 hτ (show 0 ≤ g.rate*b.density/2 by linarith)
    (by linarith) (fun i ↦ (Detour.threshold_pos m i).le)
    (P:=fun r ↦ ∃ i, ((screen fun _ ↦ L).real g j).exceptional (Detour.threshold n m) r i)
    (fun _ h ↦ h)
  rw [Detour.threshold_sum] at hr
  unfold reject
  refine (hv.1.1.or_le hτ _ _).trans (le_trans (add_le_add h₀
    ((hv.1.1.or_le hτ _ _).trans (add_le_add h₁ hr))) ?_)
  linarith only [exp_le_exp.mpr (show -(g.rate*b.density) ≤ -(g.rate*b.density/2) by linarith)]

end Lane

namespace Lane

theorem accepted_of_not_rejected (L : Lane n m) (hg : g.Scale b) (hn : 8 ≤ n)
    {X Y : j.Point} {I : Finset (Fin b.N)} (he : j.Frozen I X Y) (hi : I.card ≤ 2)
    {x : j.Tracks} (hf : ¬L.reject g j (bringHome X x)) :
    L.accepts g j Y x := by
  rw [reject,not_or,not_or,not_exists] at hf
  have hp (z) (h : ¬g.blocked j z (bringHome X x)) : g.Eligible j Y z :=
    (hg.open_of_free hi he (S:=∅) (by simp) (fun _ _ _ ↦ rfl) h).toEligible
  refine ⟨⟨hp _ hf.1,hp _ hf.2.1⟩,Detour.suitable_of_small hn (L.ramp g j Y x) ?_ hf.2.2⟩
  have hx : (screen fun _ ↦ L).Few g j Y x (fun _ ↦ x) :=
    fun _ _ _ ↦ ⟨∅,by simp,fun _ _ _ ↦ rfl⟩
  exact fun i ↦ (hx.lift hg hi he false i).trans (((screen fun _ ↦ L).real g j).top_le ..)

end Lane

end CoulombBEC
