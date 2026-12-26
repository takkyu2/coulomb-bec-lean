module

public import CoulombBEC.ActionLayers

/-!
# Pinning all initial positions recovers the row by finite averaging
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

theorem atom_product {A J : Type} [Fintype A] [AddCommGroup A] [DecidableEq A]
    [Fintype J] [DecidableEq J] (x : J → A) :
    (∏ i, atom (x i)) = atom x := by
  classical
  by_cases he : x = 0
  · simp [he,atom]
  have ha : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact he (funext h)
  obtain ⟨i,hi⟩ := ha
  rw [prod_eq_zero (mem_univ i) (by simp [atom,hi])]
  simp [atom,he]

namespace PathGrid

variable {b : Box} {τ : ℝ} (j : PathGrid b τ)

def pinnedPath (E : ℝ) (a o : j.Point) (x : j.Tracks) :=
  (∏ i, j.pin (o i - a i) (x i)) * exp (-j.act E (bringHome o x))

theorem pins_eq (a o : j.Point) (x : j.Tracks) :
    (∏ i, j.pin (o i - a i) (x i)) =
      j.freePath (bringHome o x) * atom (j.start (bringHome o x)-a) := by
  have he (i : Fin b.N) : o i-a i - -originTrack (x i) 0 =
      (j.start (bringHome o x)-a) i := by
    rw [Pi.sub_apply,start,home_eq]
    abel
  simp only [pin,pinnedWeight,he,prod_mul_distrib,atom_product]
  congr 1
  rw [freePath]
  simp_rw [grid_free_formula,home_eq,add_sub_add_right_eq_sub]
  rw [Finset.prod_comm]
  rfl

theorem raw_row (E : ℝ) (o : j.Point) (x : j.Tracks) :
    j.row E o x = j.u (j.start (bringHome o x)) * j.u o *
      (j.freePath (bringHome o x) * exp (-j.act E (bringHome o x))) := by
  rw [row,weight,ensemble,bridgeChain,bridge_factor,home_last,act,← sum_neg_distrib,exp_sum]
  simp only [← mul_neg,neg_sub,mid,gridWeight,capWeight]
  unfold freePath start
  ring

theorem pinned_average (E : ℝ) (o : j.Point) (x : j.Tracks) (G : j.Point → ℝ) :
    (𝔼 a, j.u a * j.u o * j.pinnedPath E a o x * G a) =
      j.row E o x * G (j.start (bringHome o x)) := by
  simp only [pinnedPath,j.pins_eq]
  rw [j.raw_row]
  refine Eq.trans ?_ (atom_pick (fun a ↦ j.u a * j.u o *
    (j.freePath (bringHome o x) * exp (-j.act E (bringHome o x))) * G a)
      (j.start (bringHome o x)))
  exact expect_congr rfl fun a _ ↦ by ring

end PathGrid

end CoulombBEC
