module

public import CoulombBEC.BridgeLinks

/-!
# All one-time marginals through the forward and backward discrete evolutions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {p : A → A → ℝ} {n : ℕ}

theorem symmetric_free (hp : ∀ x y, p x y = p y x) (f g : A → ℝ) :
    (𝔼 x, matAvg p f x * g x) = 𝔼 x, f x * matAvg p g x := by
  simp only [matAvg,expect_mul,mul_expect]
  rw [Finset.expect_comm]
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ ?_
  rw [hp y x]
  ring

theorem landing_symmetric (hp : ∀ x y, p x y = p y x) (W f g : A → ℝ) (n : ℕ) :
    (𝔼 x, landing p W f n x * g x) = 𝔼 x, f x * landing p W g n x := by
  induction n generalizing f with
  | zero => exact symmetric_free hp f g
  | succ n ih =>
    change (𝔼 x, landing p W (matAvg (interiorLink p W) f) n x * g x) = _
    rw [ih]
    change _ = 𝔼 x, f x * matAvg p (march p W g (n+1)) x
    rw [← symmetric_free hp]
    refine expect_congr rfl fun x _ ↦ ?_
    rw [march_link]
    change march p W f 1 x * _ = _
    rw [march_link]
    change W x * matAvg p f x * landing p W g n x = _
    ring

theorem bridge_initial (hp : ∀ x y, p x y = p y x) (W f g H : A → ℝ) (n : ℕ) :
    (𝔼 y : Fin (n+2) → A, bridgeChain p W f g y * H (y 0)) =
      𝔼 x, f x * landing p W g n x * H x := by
  have he := (bridge_total p W (fun x ↦ f x * H x) g n).trans
    (landing_symmetric hp W _ _ _)
  refine Eq.trans ?_ (he.trans ?_)
  · refine expect_congr rfl fun x _ ↦ ?_
    unfold bridgeChain
    ring
  exact expect_congr rfl fun x _ ↦ by ring

theorem bridge_final (p : A → A → ℝ) (W f g H : A → ℝ) (n : ℕ) :
    (𝔼 y : Fin (n+2) → A, bridgeChain p W f g y * H (y (Fin.last (n+1)))) =
      𝔼 x, landing p W f n x * g x * H x := by
  refine Eq.trans ?_ ((bridge_total p W f (fun x ↦ g x * H x) n).trans ?_)
  · refine expect_congr rfl fun x _ ↦ ?_
    unfold bridgeChain
    ring
  exact expect_congr rfl fun x _ ↦ by ring

theorem bridge_cut (hp : ∀ x y, p x y = p y x) (W f g H : A → ℝ) (i : Fin (n+1)) :
    (𝔼 y : Fin (n+2) → A, bridgeChain p W f g y * H (y i.castSucc)) =
      𝔼 x, march p W f i.val x * landing p W g (n-i.val) x * H x := by
  induction n generalizing f with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact bridge_initial hp W f g H 0
  | succ n ih =>
    induction i using Fin.cases with
    | zero => exact bridge_initial hp W f g H _
    | succ i =>
      have he := path_contract (bridgeLink p W (n+1)) f
        (fun y ↦ g (y (Fin.last (n+1))) * H (y i.castSucc))
      simp only [bridgeLink_start,bridgeLink_tail,← mul_assoc] at he
      rw [Fin.val_succ,Nat.succ_sub_succ_eq_sub,march_succ,← ih]
      exact he

end CoulombBEC
