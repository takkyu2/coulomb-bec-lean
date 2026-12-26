module

public import CoulombBEC.SheetTuning

/-!
# The gap estimate for an actual ground-state grid, uniform over separations
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

open Sway

variable {k n m : ℕ} [NeZero n] {g : Gate} {R K : ℝ} {a : Sway.Square k → Cell n}

variable {τ E δ : ℝ} {j : PathGrid b τ}

variable {η : ℝ} [NeZero m] {P : Frame n m k}

theorem Placed.gap (h : Placed j E δ g P)
    (ht : Tuned g τ δ η k) (hs : Sufficient b g τ η n k)
    (hw : Walk.Local j E (2*reach g k) threshold δ δ)
    (hp : j.Paid E (cap b k densityCap) threshold)
    (hc : j.Screened E g (ceiling g) P) :
    Turn.gap (panelWeight j 1 (Frame.origin (n:=n) (k:=k)))
      (panelWeight j 1 P.terminal) (j.arrival E) ≤ loss * (η/b.density) := by
  obtain ⟨α,hα,ha⟩ := ht.budget
  have hq := h.panel ht.narrow hs.calibrated.funds.large hw
  have he := h.slabs.recover hc hp hq h.cover (cover_mean h.start h.finish)
    (ht.narrow.occupancy b) hα (scale_payment b ha) h.bounded (lane_budget ht hs)
  rw [h.input,h.output] at he
  exact he

theorem frame_gap (hg : Ground b ψ) (hf : RealWave F ψ)
    (ht : Tuned g τ δ η k) (hs : Sufficient b g τ η n k)
    (he : spectral * chargeError b ψ ≤ δ)
    (hw : ∀ᶠ j in refinements b τ (form b.side ψ) F,
      Walk.Local j (form b.side ψ) (2*reach g k) threshold δ δ)
    (P : Frame n m k) :
    ∀ᶠ j in refinements b τ (form b.side ψ) F, n ∣ j.m.val →
      Turn.gap (panelWeight j 1 (Frame.origin (n:=n) (k:=k)))
        (panelWeight j 1 P.terminal) (j.arrival (form b.side ψ)) ≤ loss * (η/b.density) := by
  have c := hs.calibrated
  have hl : 2 < b.side/2 := by linarith only [c.length]
  have good {a : Sway.Square k → Cell n} (hi : Function.Injective a) :
      ∀ᶠ j in refinements b τ (form b.side ψ) F, Paired j (form b.side ψ) δ a :=
    paired (E:=form b.side ψ) hg hf hl c.grid hi ht.time c.short ht.narrow.pos ht.narrow.height he
  filter_upwards [hw,PathGrid.paid_grid hg hf (by linarith only [hl]) c.funds.large
      ht.time c.short ht.tube (cap b k densityCap) threshold,
    PathGrid.screened hg hf c (ceiling_large g) (ceiling_cover g) hs.outlay P,
    good P.origin_injective,good P.terminal_injective] with j hj hp hc ha hb hd
  exact Placed.gap ⟨c.grid,hd,ha,hb⟩ ht hs hj hp hc

end Fluct

end CoulombBEC
