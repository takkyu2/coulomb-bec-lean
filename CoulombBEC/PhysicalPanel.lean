module

public import CoulombBEC.SheetDissipation
public import CoulombBEC.SheetAssembly
public import CoulombBEC.SlabRecovery

/-!
# Population control for both faces from the actual stationary path ensemble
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

open Turn

variable {η : ℝ} {P : Frame n m k}

theorem Placed.panel (h : Placed j E δ g P) (hn : Narrow k δ η) (hd : 1 ≤ b.density)
    (hl : Walk.Local j E (2*reach g k) threshold δ δ) :
    Panel (safe j Frame.origin P.terminal) h.slabs.input h.slabs.output (j.arrival E)
      threshold (Walk.localBill/b.density) (η/b.density) := by
  rw [h.input,h.output]
  have hc : Clamp (safe j Frame.origin P.terminal)
      (panelWeight j 1 (Frame.origin (n:=n) (k:=k))) (panelWeight j 1 P.terminal) threshold :=
    zone_clamp threshold_pos.le h.start.1.nn h.finish.1.nn h.start.1.mass h.finish.1.mass
      h.start.left h.finish.right (separate P h.grid)
  have hu := face_local hn hl h.start.1 (origin_within P h.grid) hc.sourceCut
  have hv := face_local hn hl h.finish.1 (terminal_within P h.grid) hc.targetCut
  have he := (kappa_max b.N (cap_nn _ _ densityCap_pos.le) h.start.1.nn h.start.1.max
    h.start.1.mass.le).trans (hn.cap_bound b)
  refine ⟨hc,h.start.1.mass,h.finish.1.mass,zone_symmetric _ _ _,
    he.trans (div_le_div_of_nonneg_right (by linarith only [hn.pos,hn.cost]) b.density_pos.le),
    he.trans ((div_le_one b.density_pos).mpr (hn.small.trans hd)),hu.2,hv.2,?_,?_⟩
  · linarith only [hu.1,hv.1]
  refine (excluded_sum h.start h.finish).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [hn.tail]) b.density_pos.le

theorem Placed.cover (h : Placed j E δ g P) :
    Cover (safe j Frame.origin P.terminal) h.slabs.input (unionSite j Frame.origin P.terminal)
      (cap b k densityCap) threshold := by
  rw [h.input]
  exact ⟨cap_nn _ _ densityCap_pos.le,h.start.left,fun _ hx ↦ hx⟩

end Fluct

end CoulombBEC
