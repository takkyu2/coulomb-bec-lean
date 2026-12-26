module

public import CoulombBEC.TransferCoordinates

/-!
# The two marginal weights of a truncated averaging kernel
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

def crowd (v : A → ℝ) (Y : Family N A) := 𝔼 i, v (Y i)
def total (K : Kernel N A) (Y : Family N A) := 𝔼 p, K Y p
def run (K : Kernel N A) (f : Family N A → ℝ) (Y : Family N A) :=
  𝔼 p, K Y p * f (change Y p)
def flip (K : Kernel N A) : Kernel N A := fun Y p ↦ K (change Y p) (back Y p)

def limited (u v : A → ℝ) (M : ℝ) : Kernel N A := fun Y p ↦
  flag (crowd v Y ≤ M) * toll u v Y p * flag (crowd u (change Y p) ≤ M)

omit [Fintype A] in
theorem flip_flip (K : Kernel N A) : flip (flip K) = K := by
  funext Y p
  simp [flip]

omit [Fintype A] in
theorem reverse_limit (u v : A → ℝ) (M : ℝ) :
    flip (N:=N) (limited u v M) = limited v u M := by
  funext Y p
  rw [flip,limited,toll_rev,swapped,limited]
  ring

omit [Fintype A] in
theorem reverse_all (u v : A → ℝ) : flip (N:=N) (toll u v) = toll v u :=
  funext fun Y ↦ funext (toll_rev u v Y)

theorem total_toll (u v : A → ℝ) (Y : Family N A) :
    total (toll u v) Y = crowd v Y * 𝔼 a, u a := by
  rw [total,avg_pair,crowd,expect_mul]
  exact expect_congr rfl fun i _ ↦ (mul_expect univ u (v (Y i))).symm

theorem runs (K : Kernel N A) (f g : Family N A → ℝ) :
    (𝔼 Y, f Y * run K g Y) = 𝔼 Y, run (flip K) f Y * g Y := by
  simp only [run,mul_expect,expect_mul]
  rw [swap]
  apply expect_congr rfl
  intro Y _
  apply expect_congr rfl
  intro p _
  rw [swapped,flip]
  ring

theorem total_rev (K : Kernel N A) (f : Family N A → ℝ) :
    (𝔼 Y, run K f Y) = 𝔼 Y, total (flip K) Y * f Y := by
  simpa only [run,total,mul_one,one_mul] using runs K (fun _ ↦ 1) f

end Turn

end CoulombBEC
