module

public import CoulombBEC.SheetProperties
public import CoulombBEC.CollarVariance

/-!
# A common fixed-density population cap for two faces at arbitrary separation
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

variable {c : Sway.Square k → Cell n}

def unionSite (j : PathGrid b τ) (a c : Sway.Square k → Cell n) (x : j.Vertex) :=
  near b a (meshSite x) ∨ near b c (meshSite x)

def envelope (j : PathGrid b τ) (a c : Sway.Square k → Cell n) :=
  roof (unionSite j a c) (cap b k densityCap)

def safe (j : PathGrid b τ) (a c : Sway.Square k → Cell n) :=
  Turn.zone (N:=b.N) (unionSite j a c) (cap b k densityCap) threshold

theorem Paired.left (ha : Paired j E δ a) (x : j.Vertex) :
    panelWeight j 1 a x ≤ envelope j a c x :=
  below_roof _ (cap_nn _ _ densityCap_pos.le) ha.1.max
    (fun _ h ↦ Or.inl (weight_live h)) x

theorem Paired.right (hc : Paired j E δ c) (x : j.Vertex) :
    panelWeight j 1 c x ≤ envelope j a c x :=
  below_roof _ (cap_nn _ _ densityCap_pos.le) hc.1.max
    (fun _ h ↦ Or.inr (weight_live h)) x

theorem sheet_majorant (ha : Paired j E δ a) (hc : Paired j E δ c) (x : j.Vertex) :
    envelope j a c x ≤ buffer * Turn.blend (panelWeight j 2 a) (panelWeight j 2 c) x := by
  have hx := mul_nonneg buffer_pos.le (ha.2.nn x)
  have hy := mul_nonneg buffer_pos.le (hc.2.nn x)
  rw [envelope,roof,Turn.blend]
  by_cases hs : unionSite j a c x
  · rw [flag_yes hs,mul_one]
    rcases hs with h | h
    · linarith only [hy,ha.2.collar h]
    linarith only [hx,hc.2.collar h]
  rw [flag_no hs,mul_zero]
  linarith only [hx,hy]

theorem cover_mean (ha : Paired j E δ a) (hc : Paired j E δ c) :
    (𝔼 x,envelope j a c x) ≤ threshold :=
  (zone_mean (blend_one ha.2.mass hc.2.mass) (sheet_majorant ha hc)).trans
    (by unfold threshold; linarith only [buffer_pos])

theorem excluded_sum (ha : Paired j E δ a) (hc : Paired j E δ c) :
    excluded (safe j a c) (panelWeight j 1 a) (j.arrival E) +
      excluded (safe j a c) (panelWeight j 1 c) (j.arrival E) ≤ 4*buffer*(3*δ/b.density) :=
  (zone_tail buffer_pos (le_refl threshold) (sheet_majorant ha hc) ha.left hc.right _).trans
    (mul_le_mul_of_nonneg_left (blend_var ha.2.variance hc.2.variance)
      (mul_nonneg (by norm_num) buffer_pos.le))

end Fluct

end CoulombBEC
