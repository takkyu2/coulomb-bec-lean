module

public import CoulombBEC.KineticPair

/-!
# The third moment's kinetic term without assuming cubic symmetry
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

theorem second_sum (ℓ : ℝ) (p : Wave) (f : Amp N) :
    second ℓ p f = ∑ i, ∑ j, jet ℓ i (-p) (jet ℓ j p f) := by
  ext x
  rw [second, current_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_apply, current_apply, mul_sum]
  rfl

theorem grad_sum {ι : Type*} (s : Finset ι) (hf : Domain ℓ f)
    {v : ι → Amp N} (hv : ∀ i ∈ s, Domain ℓ (v i)) :
    grad ℓ f (∑ i ∈ s, v i) = ∑ i ∈ s, grad ℓ f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa using grad_mul ℓ f f 0
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Domain ℓ (v j) := fun j hj ↦ hv j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, grad_add hf (hv i (mem_insert_self i s))
      (Domain.sum s hs), ih hs]

theorem grad_expansion (hf : Regular ℓ f) (p : Wave) :
    grad ℓ (current ℓ p f) (current ℓ p f) + grad ℓ f (second ℓ p f) =
      ∑ i, ∑ j, gradPair ℓ i j p f := by
  have hd (i : Fin N) : Square (∑ j, jet ℓ i (-p) (jet ℓ j p f)) :=
    Square.sum _ fun j _ ↦ (hf.jet _ _).jet _ _
  rw [grad_eq ℓ f, second_sum, Square.dot_sum _ hf.lap (fun i _ ↦ hd i)]
  conv_lhs =>
    lhs
    rhs
    unfold current
  rw [grad_sum _ (hf.current p) (fun i _ ↦ hf.jet _ _), ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [grad_swap, current, grad_sum _ (hf.jet i p) (fun j _ ↦ hf.jet _ _),
    Square.dot_sum _ hf.lap (fun j _ ↦ (hf.jet _ _).jet _ _), ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by rw [gradPair, grad_eq ℓ f]

def kineticMoment (ℓ : ℝ) (p : Wave) (f : Amp N) :=
  ∑ i, ∑' x, cubic ℓ i p f x

theorem kinetic_moment (hf : Regular ℓ f) (p : Wave) :
    grad ℓ (current ℓ p f) (current ℓ p f) +
    grad ℓ (current ℓ (-p) f) (current ℓ (-p) f) +
    grad ℓ f (second ℓ p f) + grad ℓ (second ℓ (-p) f) f =
      kineticMoment ℓ p f := by
  rw [grad_swap ℓ (second _ _ _) f, add_right_comm _ (grad _ (current _ (-p) _) _),
    add_assoc, grad_expansion hf, grad_expansion hf, ← sum_add_distrib, kineticMoment]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  simp_rw [grad_pair_eq hf]
  simp

theorem cubic_le (ℓ : ℝ) (p : Wave) (f : Amp N) (x : Config N) :
    ∑ i, cubic ℓ i p f x ≤
      2 * N * energy ℓ p ^ 3 * f x ^ 2 + 24 * energy ℓ p ^ 2 * (free ℓ x * f x ^ 2) := by
  have hp := energy_nonneg ℓ p
  calc
    _ ≤ ∑ i, (2 * energy ℓ p ^ 3 + 6 * energy ℓ p * (4 * (energy ℓ p * energy ℓ (x i)))) *
        f x ^ 2 := by
      refine sum_le_sum fun i _ ↦ ?_
      rw [cubic, velocity_cube]
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (twiceDot_bound _ _ _) (by positivity)))
        (sq_nonneg _)
    _ = _ := by
      rw [← sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_sum, ← mul_sum, ← mul_sum, free]
      ring

theorem kinetic_moment_le (hf : Regular ℓ f) (p : Wave) :
    kineticMoment ℓ p f ≤
      2 * N * energy ℓ p ^ 3 * mass f + 24 * energy ℓ p ^ 2 * kinetic ℓ f := by
  have h := fun i (_ : i ∈ univ) ↦ cubic_summable hf i p
  rw [kineticMoment, ← Summable.tsum_finsetSum h, mass, kinetic,
    ← tsum_mul_left, ← tsum_mul_left, ← (hf.domain.1.mul_left _).tsum_add (hf.domain.2.mul_left _)]
  exact (summable_sum h).tsum_le_tsum (cubic_le ℓ p f)
    ((hf.domain.1.mul_left _).add (hf.domain.2.mul_left _))

end CoulombBEC
