module

public import CoulombBEC.ProjectedEnds

/-!
# First and exponential moments uniformly over a fixed first lane
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

namespace Frame

variable {n m k : ℕ} [NeZero n] {g : Gate} {b : Box} (P : Frame n m k)
    (U : g.Grid b n) (L : Lane n m)

def beside (p : Pick m k) : Corridor g b n m := ⟨U,L,P.lane p⟩

def initialError (k : ℕ) := 9*√(envelope k + spread k) + envelope k

theorem initialError_zero : Tendsto initialError atTop (𝓝 0) := by
  unfold initialError
  simpa using (((envelope_zero.add spread_zero).sqrt).const_mul 9).add envelope_zero

theorem initialError_nn (k : ℕ) : 0 ≤ initialError k :=
  add_nonneg (by positivity) (envelope_nn k)

theorem ends_rms : rms (fun p ↦ (P.beside U L p).endsFee) ≤ √(envelope k + spread k) := by
  apply sqrt_le_sqrt
  have hh : width k ≤ m+1 := by have := P.broad; omega
  have he := expect_le_expect (s:=univ) (fun p _ ↦ (P.beside U L p).ends_sq hh)
  rw [expect_add_distrib,Finset.expect_const univ_nonempty] at he
  exact he.trans (add_le_add (P.mean_exposure L) le_rfl)

theorem mean_reference :
    (𝔼 p, (P.beside U L p).reference) ≤ initialError k := by
  have he := (le_abs_self _).trans (rms_cs (fun p ↦ (P.beside U L p).endsFee)
    (fun _ ↦ 1))
  have hu : rms (fun _ : Pick m k ↦ (1:ℝ)) = 1 := by simp [rms,Finset.expect_const univ_nonempty]
  simp only [mul_one,hu] at he
  apply (expect_le_expect (s:=univ) (fun p _ ↦ (P.beside U L p).compress)).trans
  rw [expect_add_distrib,← mul_expect]
  exact add_le_add (mul_le_mul_of_nonneg_left (he.trans (P.ends_rms U L)) (by norm_num))
    (P.mean_exposure L)

def momentCap := exp (charge/2 * 9) * 2
theorem momentCap_pos : 0 < momentCap := by unfold momentCap; positivity

theorem exp_reference :
    (𝔼 p, exp (charge/2 * (P.beside U L p).reference)) ≤ momentCap := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (P.exp_exposure L) (exp_pos (charge/2*9)).le)
  rw [mul_expect]
  apply expect_le_expect
  intro p _
  rw [← exp_add,← mul_add,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (P.beside U L p).compress_le (half_pos charge_pos).le

end Frame

end Sway

end CoulombBEC
