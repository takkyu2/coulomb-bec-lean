module

public import CoulombBEC.DensityForce

/-!
# A mixed current and two density modes reduce exactly to structure factors
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {b : Box} {ψ : Amp b.N}

theorem kick_component_product (ℓ : ℝ) (k i : Fin N) (q p : Wave) :
    (∑ a : Axis N, component ℓ (kick k q) a * component ℓ (kick i p) a) =
      if k = i then twiceDot ℓ q p / 2 else 0 := by
  have hc (k i : Fin N) (p : Wave) (a : Fin 3) :
      component ℓ (kick k p) (i,a) = if i = k then p a * mesh ℓ else 0 := by
    by_cases h : i = k
    · simp [h,component]
    · simp [component,h]
  rw [Fintype.sum_prod_type]
  simp only [hc,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
  split
  · simp only [twiceDot]
    ring
  · simp

theorem pair_component_dot (ℓ : ℝ) (k i j : Fin N) (q p r : Wave) :
    (∑ a, component ℓ (-kick k q) a * component ℓ (-kick i p - kick j r) a) =
    (if k=i then twiceDot ℓ q p / 2 else 0) + (if k=j then twiceDot ℓ q r / 2 else 0) := by
  rw [← kick_component_product,← kick_component_product,← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  simp only [component,Pi.neg_apply,Pi.sub_apply,Int.cast_neg,Int.cast_sub]
  ring

theorem Ground.current_pair_entry (h : Ground b ψ) (i j : Fin b.N) (p r : Wave) :
    dot (current b.side (p+r) ψ) (move (-kick i p - kick j r) ψ) =
      twiceDot b.side (p+r) p / 2 * corr ψ ψ (transfer i j r) +
      twiceDot b.side (p+r) r / 2 * corr ψ ψ (transfer j i p) := by
  have hg := h.1.move (-kick i p - kick j r)
  have he := continuity_equation b.side_pos h.eigen.regular hg (form b.side ψ) (p+r)
  rw [h.stationary (hg.density _),zero_add] at he
  rw [← he,shiftForm_swap,density_move,shiftForm_sum _ b.side_pos hg (fun k _ ↦ h.1.move _)]
  simp only [fun k ↦ shiftForm_swap b.side (form b.side ψ) (move (-kick i p - kick j r) ψ)
    (move (-kick k (p+r)) ψ)]
  simp only [h.move_form,pair_component_dot,add_mul,sum_add_distrib,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,dot_move]
  simp only [kick_add,← corr_dot]
  have h₁ : -kick i p - kick j r - -(kick i p + kick i r) = transfer i j r := by
    unfold transfer
    abel
  have h₂ : -kick i p - kick j r - -(kick j p + kick j r) = transfer j i p := by
    unfold transfer
    abel
  rw [h₁,h₂]

theorem Ground.current_pair (h : Ground b ψ) (q p : Wave) :
    dot (current b.side q ψ) (densityMode (q-p) (densityMode p ψ)) =
    twiceDot b.side q p / 2 * mass (densityMode (q-p) ψ) +
    twiceDot b.side q (q-p) / 2 * mass (densityMode p ψ) := by
  have hj := h.eigen.regular.current q
  rw [density_comm,density_pair,dot_sum _ hj
    (fun i _ ↦ Domain.sum _ fun j _ ↦ h.1.move _)]
  have he (i j : Fin b.N) := h.current_pair_entry i j p (q-p)
  simp only [show p + (q-p) = q by abel] at he
  simp only [fun i ↦ dot_sum univ hj (fun j _ ↦ h.1.move (-kick i p - kick j (q-p))),
    he,sum_add_distrib,← mul_sum,density_square h.1]
  rw [sum_comm (f := fun i j ↦ corr ψ ψ (transfer j i p))]

end CoulombBEC
