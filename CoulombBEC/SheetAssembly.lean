module

public import CoulombBEC.SheetRoof
public import CoulombBEC.SheetLanes
public import CoulombBEC.SheetGeometry
public import CoulombBEC.RejectionNorm

/-!
# Admissible normalized faces and individual lanes on one fine lattice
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

structure Placed (j : PathGrid b τ) (E δ : ℝ) (g : Gate) (P : Frame n m k) : Prop where
  grid : g.Grid b n
  divides : n ∣ j.m.val
  start : Paired j E δ (Frame.origin (n:=n) (k:=k))
  finish : Paired j E δ P.terminal

theorem parcel_le (h : Fits j E δ 1 a) (hd : n ∣ j.m.val)
    (i : Sway.Square k) (x : j.Vertex) :
    parcel j (a i) x ≤ area k * panelWeight j 1 a x := by
  rw [panelWeight,profile,sheet_normalized hd,expect_eq_sum_div_card,card_univ,
    square_size,Nat.cast_pow,← show area k = (width k:ℝ)^2 from rfl,
    mul_div_cancel₀ _ (area_pos k).ne']
  exact single_le_sum (f:=fun l ↦ parcel j (a l) x)
    (fun l _ ↦ mul_nonneg (inv_nonneg.mpr ((by norm_num : (0:ℝ) ≤ 1/2).trans (h.parcel_low hd l)))
      (cloud_nn zero_lt_one _ _)) (mem_univ i)

namespace Placed

variable {P : Frame n m k} (h : Placed j E δ g P)

def slabs : j.Slabs g (ceiling g) P where
  grid := h.grid
  left i := parcel j (Frame.origin (n:=n) i)
  right i := parcel j (P.terminal i)
  start := parcel_face h.start.1 h.divides g
  finish := parcel_face h.finish.1 h.divides g

theorem input : h.slabs.input = panelWeight j 1 (Frame.origin (n:=n) (k:=k)) :=
  funext fun _ ↦ (sheet_normalized h.divides _ _ _).symm

theorem output : h.slabs.output = panelWeight j 1 P.terminal :=
  funext fun _ ↦ (sheet_normalized h.divides _ _ _).symm

theorem bounded :
    h.slabs.Bounded (safe j Frame.origin P.terminal) (area k * threshold) := by
  intro z
  refine Turn.zone_cut (area_pos k).le threshold_pos.le
    (h.slabs.start z.1.1).nn (h.slabs.finish z.1.2).nn
    (unit_parcel h.start.1 h.divides _).le (unit_parcel h.finish.1 h.divides _).le ?_ ?_
  · exact fun x ↦ (parcel_le h.start.1 h.divides _ x).trans
      (mul_le_mul_of_nonneg_left (h.start.left x) (area_pos _).le)
  exact fun x ↦ (parcel_le h.finish.1 h.divides _ x).trans
    (mul_le_mul_of_nonneg_left (h.finish.right x) (area_pos _).le)

end Placed

end Fluct

end CoulombBEC
