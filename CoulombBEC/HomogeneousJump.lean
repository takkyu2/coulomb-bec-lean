module

public import CoulombBEC.LocalMultiplier
public import CoulombBEC.GridSymmetry

/-!
# Exact averaging of one-label errors over the relative displacement
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [AddCommGroup A] [Fintype A] {u : A → ℝ} {f : Family N A → ℝ}

def overlap (u : A → ℝ) (r : A) := 𝔼 x, u x*u (x+r)

theorem overlap_one (hu : (𝔼 x,u x) = 1) : (𝔼 r, overlap u r) = 1 := by
  rw [show (𝔼 r, overlap u r) = 𝔼 x, 𝔼 r, u x * u (x+r) by simp only [overlap]; rw [Finset.expect_comm]]
  apply Eq.trans _ hu
  refine expect_congr rfl fun x _ ↦ ?_
  rw [← mul_expect,show (𝔼 r, u (x+r)) = 𝔼 z, u z from
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ ↦ rfl),hu,mul_one]

abbrev Test (N : ℕ) (A : Type) := Family N A → Fin N → A → ℝ

def relative (H : Test N A) : Kernel N A := fun Y p ↦ H Y p.1 (p.2-Y p.1)

def Uniform (H : Test N A) := ∀ Y x i r, H (Y+fun _ ↦ x) i r = H Y i r

def byStep (H : Test N A) (r : A) := 𝔼 i, 𝔼 Y, H Y i r

theorem edge_hom (u : A → ℝ) {H : Test N A} (hh : Uniform H) :
    edge u u (relative H) = 𝔼 r, overlap u r * byStep H r := by
  have ht (Y : Family N A) (i : Fin N) :
      (𝔼 x, toll u u Y (i,x) * relative H Y (i,x)) =
        𝔼 r, u (Y i) * u (Y i+r) * H Y i r := by
    symm
    refine Fintype.expect_equiv (Equiv.addLeft (Y i)) _ _ fun r ↦ ?_
    simp [relative,toll]
  simp only [edge,avg_pair,ht,byStep]
  conv_lhs =>
    arg 2
    ext Y
    rw [Finset.expect_comm]
  rw [Finset.expect_comm]
  refine expect_congr rfl fun r _ ↦ ?_
  rw [Finset.expect_comm,mul_expect]
  exact expect_congr rfl fun i _ ↦ homogeneous_avg i (fun Y ↦ H Y i r)
    (fun Y x ↦ hh Y x i r) (fun z ↦ u z*u (z+r))

end Turn

end CoulombBEC
