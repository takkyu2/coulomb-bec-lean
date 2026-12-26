module

public import CoulombBEC.RelativeBlock

/-!
# Sharp kinetic costs for longitudinal first and second derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

theorem Regular.parallel (hf : Regular ℓ f) (j : Fin N) (p : Wave) :
    Domain ℓ (longitudinal ℓ j p f) := by
  have he : longitudinal ℓ j p f =
      ∑ a : Fin 3, ((p a : ℝ)* mesh ℓ) • CoulombBEC.momentum ℓ (j,a) f := by
    funext x
    simp only [longitudinal_eq,twiceDot,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,CoulombBEC.momentum,component,mul_assoc]
  rw [he]
  exact Domain.sum _ fun a _ ↦ (hf.momentum (j,a)).scalar _

theorem Domain.parallel_sum (hf : Domain ℓ f) (p : Wave) :
    ∑ j, mass (longitudinal ℓ j p f) ≤ energy ℓ p * kinetic ℓ f := by
  rw [← hf.momentum_mass,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro j _
  rw [hf.partial_mass]
  exact hf.long_mass _ _

variable {b : Box} {ψ : Amp b.N}

theorem parallel_second (hf : Regular b.side ψ) (p : Wave) :
    ∑ j, mass (longitudinal b.side j p (longitudinal b.side j p ψ)) ≤
      energy b.side p ^ 2 * fourthKinetic b ψ := by
  have hh := ((regular_fourth hf).1.mul_left (energy b.side p ^ 2))
  have hx := hasSum_sum (s := univ) fun j (_ : j ∈ univ) ↦
    (show Summable (fun x ↦ longitudinal b.side j p (longitudinal b.side j p ψ) x ^ 2)
      from (hf.parallel j p).long_sq j p).hasSum
  refine le_trans (le_of_eq hx.tsum_eq.symm)
    ((hx.summable.tsum_le_tsum (fun x ↦ ?_) hh.summable).trans_eq hh.tsum_eq)
  rw [sum_mul,mul_sum]
  apply sum_le_sum
  intro j _
  refine (longitudinal_bound _ j _ _ x).trans ?_
  have he := energy_nonneg b.side p
  have ht := energy_nonneg b.side (x j)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (longitudinal_bound b.side j p ψ x) ht) he).trans_eq (by ring)

end CoulombBEC
