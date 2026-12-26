module

public import CoulombBEC.SharedEndpoint
public import CoulombBEC.ExtraCoordinate

/-!
# Averaging both terminal tags with exact normalization
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Transit

open Turn

variable {g : Gate} {K : ℝ} {n m : ℕ} [NeZero n] {Y : j.Point}
    {p q : Move b.N j.Vertex} {x : j.Tracks} (P Q : j.Transit g K n m)

variable [NeZero m]

def surplus (E : ℝ) (Y : j.Point) :=
  run P.cap (run Q.cap (P.bill Q E False)) Y +
  P.repeatFee Q * run P.cap (run (Q.reserve P) (P.bill Q E True)) Y

def main (E : ℝ) (Y : j.Point) := 𝔼 p, 𝔼 q, P.principal Q E Y p q

theorem repaid_eq (E : ℝ) (Y : j.Point) (p : Move b.N j.Vertex) :
    (𝔼 q, P.repaid Q E Y p q) = P.repeatFee Q * 𝔼 q, P.common Q E Y p q := by
  simp only [repaid,mul_left_comm _ (P.repeatFee Q),← mul_expect]
  exact congrArg (P.repeatFee Q * ·) (move_label p.1 (P.common Q E Y p))

theorem surplus_eq (E : ℝ) (Y : j.Point) : P.surplus Q E Y =
    𝔼 p, 𝔼 q, (P.normal Q E Y p q + P.repaid Q E Y p q) := by
  simp only [surplus,expect_add_distrib,repaid_eq,← mul_expect,normal,common,run_twice]

theorem samples_eq (E : ℝ) (Y : j.Point) :
    j.flux E Y (fun x ↦ P.sample E Y x * Q.sample E Y x) =
      𝔼 p, 𝔼 q, P.double Q E Y p q := by
  simp only [sample,expect_mul,mul_expect,flux_mean,double]
  rw [Finset.expect_comm]

variable (h : j.Usable E g K n)
include h

theorem surplus_nn (Y : j.Point) : 0 ≤ P.surplus Q E Y := by
  rw [surplus_eq]
  exact Finset.expect_nonneg fun p _ ↦ Finset.expect_nonneg fun q _ ↦
    add_nonneg (P.normal_nn Q h ..) (P.repaid_nn Q h ..)

theorem sample_pair (Y : j.Point) :
    j.flux E Y (fun x ↦ P.sample E Y x * Q.sample E Y x) ≤
      P.main Q E Y + P.surplus Q E Y := by
  rw [samples_eq,surplus_eq,main,← expect_add_distrib]
  apply expect_le_expect
  intro p _
  rw [← expect_add_distrib]
  exact expect_le_expect fun q _ ↦ P.entry_bound Q h Y p q

end Transit

end PathGrid

end CoulombBEC
