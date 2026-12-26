module

public import CoulombBEC.AverageUpdate
public import CoulombBEC.LabelHistory

/-!
# Products of predictable one-coordinate wagers leave the free mass unchanged
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N : ℕ} {A : Type} [Fintype A] [Zero A] [DecidableEq A]
  {M : (Fin N → A) → ℝ} {ζ p : A → ℝ}

def tiltBet (M : (Fin N → A) → ℝ) (ζ : A → ℝ) (i : Fin N) (x : Fin N → A) :=
  1 + (trackDrift M ζ i x * ζ (x i))/4

theorem bet_past {i j : Fin N} (h : j ≤ i) (x : Fin N → A) (a : A) :
    trackDrift M ζ j (Function.update x i a) = trackDrift M ζ j x :=
  congrArg (driftCell M ζ j) (past_congr fun _ hk ↦
    Function.update_of_ne (lt_of_lt_of_le hk h).ne _ _)

theorem tilt_cancel (hz : (𝔼 a, p a * ζ a) = 0) (M : (Fin N → A) → ℝ)
    (s : Finset (Fin N)) (i : Fin N) (hi : ∀ j ∈ s, j < i) :
    (𝔼 x : Fin N → A, (∏ j, p (x j)) * (∏ j ∈ s, tiltBet M ζ j x) *
      (trackDrift M ζ i x * ζ (x i) / 4)) = 0 := by
  rw [avg_update i]
  suffices ∀ x : Fin N → A, (𝔼 a, (∏ j, p (Function.update x i a j)) *
      (∏ j ∈ s, tiltBet M ζ j (Function.update x i a)) *
      (trackDrift M ζ i (Function.update x i a) * ζ (Function.update x i a i)/4)) = 0 by
    simp only [this]
    simp
  intro x
  let c := (∏ j ∈ univ.erase i, p (x j)) * (∏ j ∈ s, tiltBet M ζ j x) *
    trackDrift M ζ i x / 4
  refine Eq.trans (b:=c * 𝔼 a, p a * ζ a) ?_ (by rw [hz,mul_zero])
  rw [mul_expect]
  refine expect_congr rfl fun a _ ↦ ?_
  have h₁ : (∏ j ∈ univ.erase i, p (Function.update x i a j)) =
      ∏ j ∈ univ.erase i, p (x j) :=
    prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have h₂ : (∏ j ∈ s, tiltBet M ζ j (Function.update x i a)) =
      ∏ j ∈ s, tiltBet M ζ j x := by
    refine prod_congr rfl fun j hj ↦ ?_
    rw [tiltBet,bet_past (hi j hj).le,Function.update_of_ne (hi j hj).ne]
    rfl
  rw [← prod_erase_mul _ _ (mem_univ i),h₁,h₂,bet_past le_rfl,Function.update_self]
  unfold c
  ring

theorem tilt_fair (hz : (𝔼 a, p a * ζ a) = 0) (M : (Fin N → A) → ℝ)
    (s : Finset (Fin N)) :
    (𝔼 x : Fin N → A, (∏ j, p (x j)) * (∏ j ∈ s, tiltBet M ζ j x)) =
     𝔼 x : Fin N → A, ∏ j, p (x j) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | @insert i s hi ih =>
    have hn : i ∉ s := fun h ↦ lt_irrefl i (hi i h)
    simp only [prod_insert hn]
    have h (x : Fin N → A) : (∏ j, p (x j)) *
        (tiltBet M ζ i x * ∏ j ∈ s, tiltBet M ζ j x) =
        (∏ j, p (x j)) * (∏ j ∈ s, tiltBet M ζ j x) +
        (∏ j, p (x j)) * (∏ j ∈ s, tiltBet M ζ j x) *
          (trackDrift M ζ i x * ζ (x i) / 4) := by
      unfold tiltBet
      ring
    simp_rw [h]
    rw [expect_add_distrib,tilt_cancel hz M s i hi,add_zero,ih]

end CoulombBEC
