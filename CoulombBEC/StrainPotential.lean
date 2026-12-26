module

public import CoulombBEC.StrainJet

/-!
# Virial and strain multiplication terms for smooth potentials
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {W : FieldFn N} {F : Axis N → FieldFn N}

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g) (v : StrainJet ℓ N)

theorem first_potential (hd : ∀ a, AxisJet ℓ a W (F a)) (hr : ∀ x, conj (W x) = W x) :
    A.firstChange B v (W*B.val) (W*A.val) = -2 * testPair (v.drag F) B.val A.val := by
  rw [firstChange,StrainJet.drag,testPair_sum (fun a _ ↦ (v.first a a).val.mul (hd a).coeff)
    B.base.lp A.base.lp,mul_sum]
  exact sum_congr rfl fun a _ ↦ A.potential_first B (v.first a a) (hd a) hr

theorem second_potential (hd : ∀ a, AxisJet ℓ a W (F a)) (hr : ∀ x, conj (W x) = W x) :
    A.secondChange B v (W*B.val) (W*A.val) = - ∑ a, A.flux B a (v.twist F a) := by
  have hx (a : Axis N) : A.flux B a (v.twist F a) =
      ∑ c, (A.flux B a (v.d a c * F c) + A.flux B a (v.d c a * F c)) := by
    unfold StrainJet.twist
    have hm (i j : Axis N) := (v.first i j).coeff.mul (hd j).coeff
    have hn (i j : Axis N) := (v.first i j).coeff.mul (hd i).coeff
    rw [A.flux_sum B a (fun c _ ↦ (hm a c).add (hn c a))]
    exact sum_congr rfl fun c _ ↦ A.flux_add B a (hm a c) (hn c a)
  simp only [hx,sum_add_distrib]
  conv_rhs => arg 1; rhs; rw [sum_comm]
  rw [secondChange,← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib,← sum_neg_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [A.potential_second B (v.second a c c) (v.second a c a) (hd c) (hd a) hr,
    A.potential_second B (v.second a c a) (v.second a c c) (hd a) (hd c) hr,flux,flux]
  ring

end WaveFrame

end CoulombBEC
