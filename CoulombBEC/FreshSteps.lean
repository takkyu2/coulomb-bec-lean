module

public import CoulombBEC.PartialWalk

/-!
# Conditioning a product weight on all but a chosen set of increments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [AddCommGroup A] [Fintype A] [DecidableEq A]
    {p : A → ℝ} {H : (I → A) → ℝ} {s : Finset I} {c : ℝ}

def stepAvg (p : A → ℝ) (H : (I → A) → ℝ) := 𝔼 x, (∏ i, p (x i)) * H x

def OffSteps (s : Finset I) (H : (I → A) → ℝ) :=
  ∀ i ∈ s, ∀ x a, H (Function.update x i a) = H x

theorem refresh_steps (p : A → ℝ) (h : OffSteps s H) {G : (I → A) → A → ℝ}
    (hg : ∀ i ∈ s, ∀ x a, G (Function.update x i a) = G x) :
    stepAvg p (fun x ↦ H x * G x (∑ i ∈ s, x i)) =
      𝔼 x, ((∏ i ∈ sᶜ, p (x i)) * H x) * 𝔼 z, finiteWalk p s.card z * G x z := by
  let F := fun x z ↦ ((∏ i ∈ sᶜ, p (x i)) * H x) * G x z
  have hh : ∀ i ∈ s, ∀ x a, F (Function.update x i a) = F x := by
    intro i hi x a
    unfold F
    rw [h i hi,hg i hi,unchanged_prod (notMem_compl.mpr hi)]
  rw [stepAvg]
  refine Eq.trans ?_ ((subset_walk p s F hh).trans ?_)
  · refine expect_congr rfl fun x _ ↦ ?_
    simp only [F,← mul_assoc,prod_mul_prod_compl]
  · refine expect_congr rfl fun x _ ↦ ?_
    rw [mul_expect]
    exact expect_congr rfl fun z _ ↦ mul_left_comm _ _ _

theorem refresh_bound (hp : ∀ a, 0 ≤ p a) (h : OffSteps s H) (hH : ∀ x, 0 ≤ H x)
    {G : (I → A) → A → ℝ} (hg : ∀ i ∈ s, ∀ x a, G (Function.update x i a) = G x)
    (hb : ∀ x, (𝔼 z, finiteWalk p s.card z * G x z) ≤ (𝔼 a, p a)^s.card * c) :
    stepAvg p (fun x ↦ H x * G x (∑ i ∈ s, x i)) ≤ stepAvg p H * c := by
  have he := refresh_steps p h (G:=fun _ _ ↦ 1) (by intros; rfl)
  simp only [mul_one,walk_mass] at he
  rw [refresh_steps p h hg,he,expect_mul]
  refine expect_le_expect fun x _ ↦ ?_
  rw [mul_assoc ((∏ i ∈ sᶜ, p (x i))*H x)]
  exact mul_le_mul_of_nonneg_left (hb x)
    (mul_nonneg (prod_nonneg fun _ _ ↦ hp _) (hH x))

end CoulombBEC
