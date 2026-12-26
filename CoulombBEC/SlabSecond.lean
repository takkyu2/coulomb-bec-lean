module

public import CoulombBEC.SlabAverages

/-!
# Pointwise comparison with the positive part available before integration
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

variable [NeZero m]

def instrument (E : ℝ) (Y : j.Point) (x : j.Tracks) := 𝔼 p, (A.transit p).sample E Y x

theorem issued_eq (E : ℝ) (Y : j.Point) : A.issued E Y = j.flux E Y (A.instrument E Y) := by
  unfold issued instrument
  rw [flux_mean]
  rfl

theorem quad (E : ℝ) (Y : j.Point) :
    j.flux E Y (fun x ↦ A.instrument E Y x ^ 2) =
      𝔼 p, 𝔼 q, j.flux E Y (fun x ↦ (A.transit p).sample E Y x * (A.transit q).sample E Y x) := by
  simp only [sq,instrument,expect_mul,mul_expect,flux_mean]
  rw [Finset.expect_comm]

theorem second_bound (h : j.Screened E g K P) (Y : j.Point) :
    A.issued E Y ^ 2 ≤ j.arrival E Y * j.secondMove E A.input A.output Y +
      j.arrival E Y * A.expense E Y := by
  rw [issued_eq,← mul_add]
  apply (flux_jensen h.valid h.time _ _).trans
  apply mul_le_mul_of_nonneg_left _ (arrival_positive h.valid h.time _).le
  rw [quad,← A.avg_main,expense,← expect_add_distrib]
  apply expect_le_expect
  intro p _
  rw [← expect_add_distrib]
  exact expect_le_expect fun q _ ↦ (A.transit p).sample_pair (A.transit q) h.toUsable _

end Slabs

end PathGrid

end CoulombBEC
