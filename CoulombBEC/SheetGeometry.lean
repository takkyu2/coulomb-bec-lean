module

public import CoulombBEC.SheetProperties
public import CoulombBEC.StepControl

/-!
# Sheet support has fixed physical diameter and opposite sheets are disjoint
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

def reach (g : Gate) (k : ℕ) := 1 + 2*(2*g.pitch)*(width k:ℝ)

theorem reach_pos (g : Gate) (k : ℕ) : 0 < reach g k := by
  have hp := zero_lt_one.trans_le g.pitch_large
  unfold reach
  positivity

def Within (b : Box) (a : Sway.Square k → Cell n) (z : Site) (W : ℝ) :=
  ∀ x, near b a x → siteRadius b.side (x-z) ≤ W

theorem within_step {z : Site} {W : ℝ} (h : Within b a z W) (r : j.Vertex)
    (hr : Turn.validStep (panelWeight j 1 a) r) : siteRadius b.side (meshSite r) ≤ 2*W := by
  obtain ⟨x,hx⟩ := hr
  have hi := siteRadius_sub b.side_pos (meshSite (x+r)) (meshSite x) z
  refine le_trans ?_ ((hi.trans (add_le_add (h _ (weight_live (right_ne_zero_of_mul hx)))
    (h _ (weight_live (left_ne_zero_of_mul hx))))).trans_eq (two_mul _).symm)
  rw [map_add,add_sub_cancel_left]

variable (P : Frame n m k)

include P in
theorem origin_bound (hd : g.Grid b n) (z : Sway.Square k) :
    siteRadius b.side (meshSite (Frame.origin (n:=n) z)) ≤ 2*(2*g.pitch)*(width k:ℝ) := by
  have he (i : Fin 2) : (axisGap (Frame.base (n:=n) z i) 0:ℝ) ≤ width k := by
    rw [Frame.base,axisGap.positive (le_trans (z i).isLt.le P.thin)]
    exact_mod_cast (z i).isLt.le
  suffices siteRadius b.side (meshSite (Frame.origin (n:=n) z) - meshSite (0:Cell n)) ≤ 2*(2*g.pitch)*(width k:ℝ) by
    simpa using this
  apply upper_cell b.side_pos hd.high (Nat.cast_nonneg _)
  intro i
  fin_cases i
  · simp [Frame.origin,axisGap.zero]
  · exact he 0
  exact he 1

include P in
theorem origin_within (hd : g.Grid b n) :
    Within b (Frame.origin (n:=n) (k:=k)) 0 (reach g k) := by
  rintro x ⟨z,hz⟩
  rw [sub_zero]
  have hi := siteRadius_add b.side_pos (x-meshSite (Frame.origin (n:=n) z)) (meshSite (Frame.origin (n:=n) z))
  rw [sub_add_cancel] at hi
  exact hi.trans (add_le_add hz (origin_bound P hd z))

theorem terminal_within (hd : g.Grid b n) :
    Within b P.terminal (meshSite P.offset) (reach g k) := by
  rintro x ⟨z,hz⟩
  rw [P.terminal_eq,map_add,add_comm,← sub_sub] at hz
  simpa only [sub_zero] using origin_within P hd (x-meshSite P.offset) ⟨z,hz⟩

theorem separate (hd : g.Grid b n) (x : j.Vertex) :
    panelWeight j 1 (Frame.origin (n:=n) (k:=k)) x * panelWeight j 1 P.terminal x = 0 := by
  by_contra h
  obtain ⟨i,hi⟩ := weight_live (left_ne_zero_of_mul h)
  obtain ⟨l,hl⟩ := weight_live (right_ne_zero_of_mul h)
  have hr : 1 ≤ g.radius := by linarith only [g.radius_floor]
  have he := hd.unique (hl.trans hr) (hi.trans hr)
  have hx : ((m+1:ℕ):ZMod n) = (0:ℕ) := by
    rw [Nat.cast_zero]
    exact congrFun he 0
  have := Lane.cast_distinct P.size (Nat.zero_le _) hx
  omega

end Fluct

end CoulombBEC
