module

public import CoulombBEC.MovingCharge
public import CoulombBEC.LogTilt

/-!
# A single labelled bridge in an arbitrary external field
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ B A M : ℝ}

namespace PathGrid

variable (j : PathGrid b τ)

abbrev Background := Fin j.n → j.Vertex → ℝ
def activeTrack (B : ℝ) (x : j.Track) := inTube b.side B j.dyadic x
def tubeBase (B : ℝ) (y : j.Vertex) (x : j.Track) :=
  j.pin y x * flag (j.activeTrack B x)
def fieldBill (F : j.Background) (x : j.Track) :=
  ∑ i, j.s * F i (j.tagPosition x i)
def tubeLaw (B : ℝ) (y : j.Vertex) (F : j.Background) (x : j.Track) :=
  j.tubeBase B y x * exp (-j.fieldBill F x)
def tubePartition (B : ℝ) (y : j.Vertex) (F : j.Background) := 𝔼 x, j.tubeLaw B y F x

def trimPotential (B : ℝ) (F : j.Vertex → ℝ) (a : j.Vertex) :=
  if siteRadius b.side (meshSite a) ≤ B/8 then |F a| else 0

def Budget (B : ℝ) (F : j.Background) (A : ℝ) :=
  ∃ w : Fin j.n → ℝ, (∀ i, 0 ≤ w i) ∧
    (∀ i, SpatialBound b.side (w i) (j.trimPotential B (F i))) ∧
    (∀ i a, siteRadius b.side (meshSite a) ≤ B/8 → -(w i) ≤ F i a) ∧
    (∑ i, timeSlice j.s i * w i) ≤ A

theorem trim_nn (B : ℝ) (G : j.Vertex → ℝ) (a : j.Vertex) :
    0 ≤ j.trimPotential B G a := by unfold trimPotential; split <;> simp [abs_nonneg]

theorem tubeBase_nn (hτ : 0 < τ) (B : ℝ) (y : j.Vertex) (x : j.Track) :
    0 ≤ j.tubeBase B y x :=
  mul_nonneg (pinnedWeight_nn b.side_pos (j.step_pos hτ) _ _) (flag_nn _)

theorem tubeLaw_nn (hτ : 0 < τ) (B : ℝ) (y : j.Vertex) (F : j.Background) (x : j.Track) :
    0 ≤ j.tubeLaw B y F x :=
  mul_nonneg (j.tubeBase_nn hτ _ _ _) (exp_pos _).le

theorem pin_total (y : j.Vertex) : (𝔼 x, j.pin y x) = j.walk y :=
  pinned_total _ _ _ _

theorem Fine.walk_pos {j : PathGrid b τ} (h : j.Fine M) (hτ : 0 < τ) (y : j.Vertex) :
    0 < j.walk y := by
  have hh := (h.1.step _ (Nat.succ_pos _) le_rfl).low y
  have hp := siteHeat_pos b.side_pos (mul_pos (show 0 < ((j.n+1:ℕ):ℝ) by positivity)
    (j.step_pos hτ)) (meshSite y)
  unfold walk
  linarith only [hh,hp]

theorem Fine.half {j : PathGrid b τ} (h : j.Fine M) (hl : 1 ≤ b.side)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B) {y : j.Vertex}
    (hy : siteRadius b.side (meshSite y) ≤ B/128) :
    j.walk y / 2 ≤ 𝔼 x, j.tubeBase B y x := by
  refine (tube_pinned hl (j.step_pos hτ) j.dyadic (by push_cast; exact j.duration)
    hτ ht hb hu h.1 hy).trans_eq ?_
  refine expect_congr rfl fun x _ ↦ ?_
  rw [tubeBase,pin,pinnedWeight,activeTrack]
  ring

end PathGrid

end CoulombBEC
