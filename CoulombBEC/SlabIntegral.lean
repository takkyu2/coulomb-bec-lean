module

public import CoulombBEC.SlabSecond

/-!
# Uniform vanishing prefactor for the accepted positive-part error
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

theorem mean_cost (h : j.Screened E g K P) (p : Pick m k) :
    (𝔼 q, 𝔼 Y, j.arrival E Y * (A.transit p).surplus (A.transit q) E Y) ≤
      Transit.cost g K τ / b.density * Frame.damped k := by
  have hh (q) : (A.transit p).measured (A.transit q) E :=
    h.weighed A.grid p q
  have hx := expect_le_expect (s:=univ) fun q _ ↦
    (A.transit p).terminal_cost (A.transit q) h.toUsable (hh q)
  rw [← mul_expect] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (P.mean_amp A.grid (P.lane p) h.highDensity)
    (div_nonneg (Transit.cost_nn g h.pos τ) b.density_pos.le))

theorem expense_mean (h : j.Screened E g K P) :
    (𝔼 Y, j.arrival E Y * A.expense E Y) ≤
      Transit.cost g K τ / b.density * Frame.damped k := by
  simp only [expense,mul_expect]
  rw [Finset.expect_comm]
  apply expect_le univ_nonempty
  intro p _
  rw [Finset.expect_comm]
  exact A.mean_cost h p

theorem issued_error (h : j.Screened E g K P) :
    (𝔼 Y, max (A.issued E Y ^ 2 -
        j.arrival E Y * j.secondMove E A.input A.output Y) 0) ≤
      Transit.cost g K τ / b.density * Frame.damped k := by
  apply le_trans _ (A.expense_mean h)
  exact expect_le_expect fun Y _ ↦ max_le (sub_le_iff_le_add'.mpr (A.second_bound h Y))
    (mul_nonneg (arrival_positive h.valid h.time Y).le (A.expense_nn h Y))

end Slabs

end PathGrid

end CoulombBEC
