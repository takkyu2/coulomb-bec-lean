module

public import CoulombBEC.Definitions

/-!
# Averaging after exposing one tile

Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean
(BH/ChoicesOfPaths.lean, commit 7a1e0cbc6633c42036516b65c4211b0ca1f0aad2,
blob 39189a8a4f819821d2c433f6269b2048c65e4f12; Apache License 2.0, see LICENSE).
Modified for square inverse distance on the periodic continuum grid.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

def uniform {Ω : Type} [Fintype Ω] : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x, f x) / Fintype.card Ω
  map_add' f g := by simp [sum_add_distrib,add_div]
  map_smul' c f := by simp [← mul_sum,mul_div_assoc]

variable {Ω T : Type} [Fintype Ω] [Fintype T]

theorem uniform_def (f : Ω → ℝ) : uniform f = (∑ x, f x) / Fintype.card Ω := rfl

theorem uniform_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem uniform_nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ uniform f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem uniform_const (Ω : Type) [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    uniform (fun _ : Ω => c) = c := by
  rw [uniform_def,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem uniform_scale (c : ℝ) (f : Ω → ℝ) :
    uniform (fun x => c*f x) = c*uniform f := by
  simp only [uniform_def,← mul_sum,mul_div_assoc]

theorem uniform_mul (f : Ω → ℝ) (c : ℝ) :
    uniform (fun x => f x*c) = uniform f*c := by
  simp only [uniform_def,← sum_mul,div_mul_eq_mul_div]

theorem uniform_sum {ι : Type} (s : Finset ι) (F : ι → Ω → ℝ) :
    uniform (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, uniform (F i) := by
  simp only [uniform_def,← sum_div]
  rw [sum_comm]

theorem uniform_product (f : Ω × T → ℝ) :
    uniform f = uniform (fun x => uniform (fun y => f (x,y))) := by
  simp only [uniform_def,Fintype.card_prod,Fintype.sum_prod_type,← sum_div,div_div,
    Nat.cast_mul,mul_comm (Fintype.card T:ℝ)]

theorem uniform_exchange (F : Ω → T → ℝ) :
    uniform (fun x => uniform (F x)) = uniform (fun y => uniform fun x => F x y) := by
  simp only [uniform_def,← sum_div,div_div,mul_comm (Fintype.card T:ℝ)]
  rw [sum_comm]

theorem uniform_perm (f : Ω → ℝ) (e : Equiv.Perm Ω) : uniform (fun x => f (e x)) = uniform f :=
  congrArg (fun t : ℝ => t / Fintype.card Ω) (Equiv.sum_comp e f)

variable {ι : Type} [DecidableEq ι] {B : ι → Type}

def revealSwap (i : ι) : Equiv.Perm ((∀ j, B j) × B i) where
  toFun p := (Function.update p.1 i p.2,p.1 i)
  invFun p := (Function.update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype ι] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

theorem uniform_reveal (f : (∀ i, B i) → ℝ) (i : ι) :
    uniform f = uniform (fun x => uniform (fun y => f (Function.update x i y))) := by
  have he := uniform_perm (fun p : (∀ i, B i) × B i => f p.1) (revealSwap i)
  rw [uniform_product,uniform_product (fun p : (∀ i, B i) × B i => f p.1)] at he
  simp only [uniform_const] at he
  exact he.symm

theorem uniform_fresh (i : ι) (f g : (∀ j, B j) → ℝ) (c : ℝ)
    (hf : ∀ x, 0 ≤ f x) (he : ∀ x y, f (Function.update x i y) = f x)
    (hg : ∀ x, uniform (fun y => g (Function.update x i y)) ≤ c) :
    uniform (fun x => f x * g x) ≤ c * uniform f := by
  rw [uniform_reveal _ i,← uniform_scale]
  apply uniform_mono
  intro x
  simp only [he,uniform_scale]
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hg x) (hf x)

theorem uniform_eq (f : Ω → ℝ) : uniform f = 𝔼 x, f x := by
  rw [uniform_def,expect_eq_sum_div_card,card_univ]

end Sway

end CoulombBEC
