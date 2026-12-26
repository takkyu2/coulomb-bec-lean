module

public import CoulombBEC.AverageUpdate

/-!
# Haar-normalized convolution densities on a finite abelian group
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

def atom (a : A) : ℝ := if a = 0 then (Fintype.card A:ℝ) else 0

def finiteWalk (p : A → ℝ) : ℕ → A → ℝ
  | 0 => atom
  | n+1 => fun z ↦ 𝔼 a, p a * finiteWalk p n (z-a)

theorem atom_test (G : A → ℝ) : (𝔼 a, atom a * G a) = G 0 := by
  have hc : (Fintype.card A:ℝ) ≠ 0 := by positivity
  rw [expect_eq_sum_div_card]
  simp only [atom,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,card_univ]
  exact mul_div_cancel_left₀ _ hc

theorem atom_pick (G : A → ℝ) (z : A) : (𝔼 a, G a * atom (z - a)) = G z := by
  refine Eq.trans (b:=𝔼 x, atom x * G (z-x)) ?_ (by rw [atom_test (fun x ↦ G (z-x)),sub_zero])
  refine Fintype.expect_equiv (Equiv.subLeft z) _ _ fun a ↦ ?_
  change _ = atom (z-a) * G (z-(z-a))
  rw [sub_sub_cancel,mul_comm]

theorem finiteWalk_one (p : A → ℝ) : finiteWalk p 1 = p := by
  funext z
  exact atom_pick p z

theorem walk_step (p : A → ℝ) (n : ℕ) (G : A → ℝ) :
    (𝔼 z, finiteWalk p (n+1) z * G z) =
      𝔼 x, finiteWalk p n x * 𝔼 a, p a * G (a+x) := by
  simp only [finiteWalk,expect_mul,mul_expect]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine expect_congr rfl fun a _ ↦ ?_
  symm
  refine Fintype.expect_equiv (Equiv.addLeft a) _ _ fun x ↦ ?_
  change _ = p a * finiteWalk p n (a+x-a) * G (a+x)
  rw [add_sub_cancel_left]
  ring

theorem walk_nn {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (n : ℕ) (a : A) :
    0 ≤ finiteWalk p n a := by
  induction n generalizing a with
  | zero => simp only [finiteWalk,atom]; split <;> positivity
  | succ n ih => exact Finset.expect_nonneg fun x _ ↦ mul_nonneg (hp x) (ih _)

theorem walk_mass (p : A → ℝ) (n : ℕ) :
    (𝔼 a, finiteWalk p n a) = (𝔼 a, p a)^n := by
  induction n with
  | zero => simpa [finiteWalk] using atom_test (A:=A) (fun _ ↦ 1)
  | succ n ih =>
    have hh := walk_step p n (fun _ ↦ 1)
    simp only [mul_one,← expect_mul,ih] at hh
    exact hh.trans (pow_succ _ _).symm

end CoulombBEC
