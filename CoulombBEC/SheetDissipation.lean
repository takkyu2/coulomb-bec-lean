module

public import CoulombBEC.SheetGeometry
public import CoulombBEC.DissipationWindow

/-!
# Matching the block dissipation and height errors to a given target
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

variable {η : ℝ}

structure Narrow (k : ℕ) (δ η : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1
  height : densityCap / area k ≤ δ
  cost : 8*δ ≤ η
  tail : 12*buffer*δ ≤ η
  count : 128*threshold*δ ≤ η

theorem Narrow.cap_bound (h : Narrow k δ η) (b : Box) :
    cap b k densityCap/b.N ≤ δ/b.density := by
  rw [cap_count]
  exact div_le_div_of_nonneg_right h.height b.density_pos.le

theorem Narrow.occupancy (h : Narrow k δ η) (b : Box) :
    128*threshold*(cap b k densityCap/b.N) ≤ η/b.density := by
  refine (mul_le_mul_of_nonneg_left (h.cap_bound b)
    (mul_nonneg (by norm_num) threshold_pos.le)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h.count b.density_pos.le

theorem face_local {z : Site} (hn : Narrow k δ η)
    (hl : Walk.Local j E (2*reach g k) threshold δ δ) (ha : Fits j E δ 1 a)
    (hw : Within b a z (reach g k)) {R : j.Point → Prop}
    (hc : Cut R (panelWeight j 1 a) (panelWeight j 1 a) threshold) :
    let u := panelWeight j 1 a
    let f := j.arrival E
    let q := Turn.restrict R f
    2 * localVar u f ≤ Walk.localBill/b.density ∧
      square (Turn.shift u u q - q) ≤ η/b.density := by
  have he := hl _ _ _ hc ha.mass ha.max (cap_nn _ _ densityCap_pos.le)
    (hn.cap_bound b) (within_step hw)
  refine ⟨he.1,he.2.trans ?_⟩
  calc
    _ ≤ 2*(3*δ/b.density + δ/b.density) :=
      mul_le_mul_of_nonneg_left (add_le_add_left ha.variance _) zero_le_two
    _ = 8*δ/b.density := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hn.cost b.density_pos.le

end Fluct

end CoulombBEC
