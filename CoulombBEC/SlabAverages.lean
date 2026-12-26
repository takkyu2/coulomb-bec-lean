module

public import CoulombBEC.RetainedMoves

/-!
# Independent averaging of the four anchor cells in the main term
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Slabs

open Turn Sway

variable {g : Gate} {K : ℝ} {n m k : ℕ} [NeZero n] {P : Frame n m k}
    (A : j.Slabs g K P)

theorem cross_avg {R S : Type} [Fintype R] [Fintype S] (G : R → R → S → S → ℝ) :
    (𝔼 p, 𝔼 q, 𝔼 i, 𝔼 l, G p q i l) = 𝔼 i, 𝔼 l, 𝔼 p, 𝔼 q, G p q i l := by
  have he : (𝔼 p : R × R, 𝔼 i : S × S, G p.1 p.2 i.1 i.2) =
      𝔼 i : S × S, 𝔼 p : R × R, G p.1 p.2 i.1 i.2 := by rw [Finset.expect_comm]
  simpa only [avg_pair] using he

theorem avg_complete (E : ℝ) (Y : j.Point) :
    (𝔼 z, (A.transit z).complete E Y) = j.firstMove E A.input A.output Y := by
  unfold Transit.complete firstMove Turn.single
  rw [Finset.expect_comm]
  exact expect_congr rfl fun p _ ↦ by
    simp only [Transit.raw,← expect_mul,avg_fee,rate,keepOne]

theorem avg_main (E : ℝ) (Y : j.Point) :
    (𝔼 z, 𝔼 w, (A.transit z).main (A.transit w) E Y) = j.secondMove E A.input A.output Y := by
  unfold Transit.main secondMove Turn.double
  rw [cross_avg]
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun q _ ↦ ?_
  simp only [Transit.principal,keepTwo_eq,← expect_mul,← mul_expect,avg_fee,rate]

variable [NeZero m]

def issued (E : ℝ) (Y : j.Point) := 𝔼 p, (A.transit p).accepted E Y
def expense (E : ℝ) (Y : j.Point) :=
  𝔼 p, 𝔼 q, (A.transit p).surplus (A.transit q) E Y

theorem issued_nn (h : j.Screened E g K P) (Y : j.Point) : 0 ≤ A.issued E Y :=
  Finset.expect_nonneg fun _ _ ↦ Transit.accepted_nn _ h.toUsable _

theorem issued_le (h : j.Screened E g K P) (Y : j.Point) :
    A.issued E Y ≤ j.firstMove E A.input A.output Y := by
  rw [← A.avg_complete]
  exact expect_le_expect fun _ _ ↦ Transit.complete_lo _ h.toUsable _

theorem expense_nn (h : j.Screened E g K P) (Y : j.Point) : 0 ≤ A.expense E Y :=
  Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦
    Transit.surplus_nn _ _ h.toUsable _

end Slabs

end PathGrid

end CoulombBEC
