module

public import CoulombBEC.Refresh
public import CoulombBEC.FiniteWalk

/-!
# A pinned complement represents a partial average under the full uniform law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]

def batchWeight (s : Finset I) (g : I → A → ℝ) (x : I → A) := ∏ i ∈ s, g i (x i)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem uses_batch (s : Finset I) (g : I → A → ℝ) : Uses s (batchWeight s g) :=
  fun _ _ he ↦ prod_congr rfl fun i hi ↦ congrArg (g i) (he i hi)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem batch_nn {s : Finset I} {g : I → A → ℝ} (hg : ∀ i ∈ s, ∀ a, 0 ≤ g i a)
    (x : I → A) : 0 ≤ batchWeight s g x := prod_nonneg fun i hi ↦ hg i hi _

omit [Fintype I] [Fintype A] in
theorem batch_update {s : Finset I} {i : I} (hi : i ∈ s) (g : I → A → ℝ)
    (x : I → A) (a : A) :
    batchWeight s g (Function.update x i a) = batchWeight (s.erase i) g x * g i a := by
  rw [batchWeight,← prod_erase_mul _ _ hi,Function.update_self]
  exact congrArg (· * _) ((uses_batch _ g).update (notMem_erase i s) x a)

theorem avg_batch [Nonempty A] (s : Finset I) (g : I → A → ℝ) :
    (𝔼 x, batchWeight s g x) = ∏ i ∈ s, 𝔼 a, g i a := by
  induction s using Finset.induction_on with
  | empty => simp [batchWeight]
  | @insert i s hi ih =>
    rw [avg_update i,prod_insert hi]
    simp only [batch_update (mem_insert_self i s),erase_insert hi,← mul_expect,← expect_mul,ih]
    ring

variable [AddCommGroup A] [DecidableEq A]

def holdRest (s : Finset I) (x : I → A) := batchWeight sᶜ (fun i a ↦ atom (x i - a))

theorem hold_nn (s : Finset I) (x y : I → A) : 0 ≤ holdRest s x y :=
  batch_nn (s:=sᶜ) (g:=fun i a ↦ atom (x i - a))
    (fun _ _ _ ↦ by unfold atom; split <;> positivity) y

theorem hold_forces {s : Finset I} {x y : I → A} (he : holdRest s x y ≠ 0)
    (i : I) (hi : i ∉ s) : y i = x i := by
  have hp := (prod_ne_zero_iff.mp he) i (mem_compl.mpr hi)
  by_contra h
  exact hp (by simp [atom,sub_eq_zero,Ne.symm h])

theorem hold_mass (s : Finset I) (x : I → A) : (𝔼 y, holdRest s x y) = 1 := by
  rw [holdRest,avg_batch]
  exact prod_eq_one fun i _ ↦ by simpa using atom_pick (fun _ : A ↦ 1) (x i)

theorem redraw_eq (s : Finset I) (f : (I → A) → ℝ) (x : I → A) :
    redraw s f x = 𝔼 y, holdRest s x y * f y := by
  have he (y) : holdRest s x y * f y = holdRest s x y * f (patch s x y) := by
    by_cases hy : holdRest s x y = 0
    · simp [hy]
    have hh : patch s x y = y := by
      funext i
      by_cases hi : i ∈ s
      · rw [patch_in hi]
      rw [patch_out hi,hold_forces hy i hi]
    rw [hh]
  have hu : Uses s (fun y ↦ f (patch s x y)) := by
    intro y z hy
    exact congrArg f (funext fun i ↦ by
      by_cases hi : i ∈ s
      · rw [patch_in hi,patch_in hi,hy i hi]
      rw [patch_out hi,patch_out hi])
  have hh : Uses sᶜ (holdRest s x) := uses_batch _ (fun i a ↦ atom (x i - a))
  simp_rw [he]
  rw [hh.independent hu (disjoint_compl_left (a:=s)),hold_mass,one_mul]
  rfl

end CoulombBEC
