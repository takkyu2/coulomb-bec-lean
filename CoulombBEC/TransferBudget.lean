module

public import CoulombBEC.TransferTrail

/-!
# Reduction of one- and two-label costs to the local entropy bill
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

def tab (u : A → ℝ) (d : Tags N A) (Y : Family N A) :=
  𝔼 i, u (Y i) * d Y i

def invoice (u : A → ℝ) (f : Family N A → ℝ) (d : Tags N A) :=
  𝔼 Y, f Y ^ 2 * tab u d Y

theorem edge_labels {v : A → ℝ} (hv : (𝔼 x, v x) = 1)
    (u : A → ℝ) (c : Tags N A) :
    edge v u (fun Y p ↦ c Y p.1) = 𝔼 Y, tab u c Y := by
  refine expect_congr rfl fun Y _ ↦ ?_
  rw [avg_pair]
  refine expect_congr rfl fun i _ ↦ ?_
  change (𝔼 x, u (Y i) * v x * c Y i) = _
  rw [← expect_mul,← mul_expect,hv,mul_one]

def table (u : A → ℝ) (d : Twins N A) (Y : Family N A) :=
  𝔼 i, 𝔼 k, u (Y i) * u (Y k) * (flag (k ≠ i) * d Y k i)

theorem trail_labels {u v : A → ℝ} (hv : (𝔼 x, v x) = 1)
    (h : ∀ x, u x*v x = 0) (c : Twins N A) :
    trail v u (fun Y p q ↦ c Y q.1 p.1) = 𝔼 Y, table u c Y := by
  rw [trail_parallel (fun x ↦ (mul_comm (v x) _).trans (h x))]
  refine expect_congr rfl fun Y _ ↦ ?_
  rw [avg_pair,table]
  refine expect_congr rfl fun i _ ↦ ?_
  simp_rw [avg_pair]
  rw [Finset.expect_comm]
  refine expect_congr rfl fun k _ ↦ ?_
  simp only [toll,ne_comm (a:=i) (b:=k),← expect_mul,← mul_expect,hv,mul_one]

omit [Fintype A] in
theorem table_pull (u : A → ℝ) (d : Twins N A) (Y : Family N A) (a : ℝ) :
    table u (fun Z i k ↦ a * d Z i k) Y = a * table u d Y := by
  simp only [table,mul_expect]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by ring

end Turn

end CoulombBEC
