module

public import CoulombBEC.PathNorm

/-!
# Symmetric links and potential weights at interior vertices
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [Fintype A] {n : ℕ}

def interiorLink (p : A → A → ℝ) (W : A → ℝ) (x y : A) := W x * p x y

def bridgeLink (p : A → A → ℝ) (W : A → ℝ) (n : ℕ) (i : Fin (n+1)) : A → A → ℝ :=
  Fin.lastCases p (fun _ ↦ interiorLink p W) i

def bridgeChain (p : A → A → ℝ) (W f g : A → ℝ) (x : Fin (n+2) → A) :=
  f (x 0) * pathProd (bridgeLink p W n) x * g (x (Fin.last (n+1)))

def march (p : A → A → ℝ) (W f : A → ℝ) (n : ℕ) := (matAvg (interiorLink p W))^[n] f

def landing (p : A → A → ℝ) (W f : A → ℝ) (n : ℕ) := matAvg p (march p W f n)

variable (p : A → A → ℝ) (W f g : A → ℝ)

omit [Fintype A] in
@[simp] theorem bridgeLink_end : bridgeLink p W n (Fin.last n) = p := by simp [bridgeLink]

omit [Fintype A] in
@[simp] theorem bridgeLink_mid (i : Fin n) :
    bridgeLink p W n i.castSucc = interiorLink p W := by simp [bridgeLink]

omit [Fintype A] in
@[simp] theorem bridgeLink_start : bridgeLink p W (n+1) 0 = interiorLink p W :=
  bridgeLink_mid p W (0 : Fin (n+1))

omit [Fintype A] in
@[simp] theorem bridgeLink_tail (i : Fin (n+1)) :
    bridgeLink p W (n+1) i.succ = bridgeLink p W n i := by
  induction i using Fin.lastCases with
  | last => rw [Fin.succ_last,bridgeLink_end,bridgeLink_end]
  | cast i => rw [Fin.succ_castSucc,bridgeLink_mid,bridgeLink_mid]

theorem march_succ (n : ℕ) :
    march p W f (n+1) = march p W (matAvg (interiorLink p W) f) n := rfl

theorem march_link (n : ℕ) (x : A) :
    march p W f (n+1) x = W x * landing p W f n x := by
  rw [march,Function.iterate_succ_apply',landing,march]
  simp only [matAvg,interiorLink,mul_assoc,mul_expect]

theorem trip_bridge (n : ℕ) :
    trip (bridgeLink p W n) f g = 𝔼 x, landing p W f n x * g x := by
  induction n generalizing f with
  | zero =>
    rw [trip_cons,trip_nil]
    change (𝔼 x, matAvg (bridgeLink p W 0 (Fin.last 0)) f x * g x) = _
    rw [bridgeLink_end]
    rfl
  | succ n ih =>
    rw [trip_cons,bridgeLink_start]
    simp_rw [bridgeLink_tail]
    exact ih _

theorem bridge_total (n : ℕ) :
    (𝔼 x : Fin (n+2) → A, bridgeChain p W f g x) =
      𝔼 z, landing p W f n z * g z := trip_bridge p W f g n

end CoulombBEC
