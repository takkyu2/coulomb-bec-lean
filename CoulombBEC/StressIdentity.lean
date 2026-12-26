module

public import CoulombBEC.StressOperator

/-!
# The stress commutator between actual eigenstates, without differentiating the singular potential
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem free_stress (hf : Regular ℓ f) (hg : Regular ℓ g) (p : Wave) :
    grad ℓ g (stressOperator ℓ p f) - grad ℓ f (stressOperator ℓ (-p) g) =
      kineticBracket ℓ p f g := by
  simp only [grad_eq,stressOperator,
    Square.dot_sum _ hg.lap (fun i _ ↦ hf.stressBlock_sq i p),
    Square.dot_sum _ hf.lap (fun i _ ↦ hg.stressBlock_sq i (-p)),← sum_sub_distrib,kineticBracket]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 := product_summable hg.lap (hf.stressBlock_sq i p)
  have h2 := product_summable hf.lap (hg.stressBlock_sq i (-p))
  have h3 : Summable (fun x ↦ lap ℓ g (x+kick i p) * stressBlock ℓ i p f (x+kick i p)) :=
    (Equiv.addRight (kick i p)).summable_iff.mpr h1
  rw [dot_eq,dot_eq,dot_eq,← tsum_shift (fun x ↦ lap ℓ g x * stressBlock ℓ i p f x) (kick i p),
    ← h3.tsum_sub h2]
  refine tsum_congr fun x ↦ ?_
  simp only [lap,free_kick,stressBlock,stressSource,longitudinal_eq,move,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,kick_neg,neg_neg,add_neg_cancel_right,twiceDot_neg_left,
    velocity]
  ring

def potentialBracket (b : Box) (p : Wave) (f g : Amp b.N) :=
  interaction (green b.side) g (stressOperator b.side p f) -
    interaction (green b.side) f (stressOperator b.side (-p) g)

variable {b : Box} {ψ z : Amp b.N} {E : ℝ}

theorem Ground.stress_identity (h : Ground b ψ) (hz : Eigen b E z) (p : Wave) :
    (E - form b.side ψ) * kineticStress b.side p ψ z =
      4 * (kineticBracket b.side p ψ z + potentialBracket b p ψ z) := by
  have hf := h.eigen.regular
  have hg := hz.regular
  have ht := hz.strong (hf.stress_sq p) (h.2.1.stress _ _)
  have hu := h.eigen.strong (hg.stress_sq (-p)) (hz.2.1.stress _ _)
  rw [shiftForm,← stressOperator_adjoint hf hg p] at hu
  rw [shiftForm] at ht
  rw [kineticStress_op hf hg.domain.1,← free_stress hf hg,potentialBracket]
  linear_combination -4*ht + 4*hu

end CoulombBEC
