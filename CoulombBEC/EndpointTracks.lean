module

public import CoulombBEC.PathProduct

/-!
# Coordinates of a path relative to its terminal configuration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [AddCommGroup A] {N n : ℕ}

def bringHome (z : Fin N → A) (x : Fin N → Fin n → A) : Fin (n+1) → Fin N → A :=
  Fin.snoc (fun t i ↦ x i t + z i) z

@[simp] theorem home_last (z : Fin N → A) (x : Fin N → Fin n → A) :
    bringHome z x (Fin.last n) = z := by simp [bringHome]

@[simp] theorem home_cast (z : Fin N → A) (x : Fin N → Fin n → A) (i : Fin n) (a : Fin N) :
    bringHome z x i.castSucc a = x a i + z a := by simp [bringHome]

def relativeTrails : (Fin (n+1) → Fin N → A) ≃ (Fin N → A) × (Fin N → Fin n → A) where
  toFun y := (y (Fin.last n),fun i t ↦ y t.castSucc i - y (Fin.last n) i)
  invFun w := bringHome w.1 w.2
  left_inv y := by
    funext t i
    induction t using Fin.lastCases <;> simp
  right_inv := by
    rintro ⟨z,x⟩
    simp

theorem avg_trails [Fintype A] (H : (Fin (n+1) → Fin N → A) → ℝ) :
    (𝔼 y, H y) = 𝔼 z, 𝔼 x, H (bringHome z x) := by
  have h := Fintype.expect_equiv (relativeTrails (n:=n) (N:=N) (A:=A)).symm
    (fun p ↦ H (bringHome p.1 p.2)) H (fun _ ↦ rfl)
  rw [avg_pair] at h
  exact h.symm

def originTrack (v : Fin n → A) : Fin (n+1) → A := Fin.snoc v 0

theorem home_eq (z : Fin N → A) (x : Fin N → Fin n → A) (t : Fin (n+1)) (a : Fin N) :
    bringHome z x t a = originTrack (x a) t + z a := by
  induction t using Fin.lastCases <;> simp [originTrack]

end CoulombBEC
