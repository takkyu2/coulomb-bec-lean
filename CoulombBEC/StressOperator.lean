module

public import CoulombBEC.KineticBracket

/-!
# Divergence form of the longitudinal kinetic stress on the operator domain
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

def stressBlock (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) :=
  longitudinal ℓ i p (move (-kick i p) (longitudinal ℓ i p f))

def stressOperator (ℓ : ℝ) (p : Wave) (f : Amp N) : Amp N :=
  ∑ i, stressBlock ℓ i p f

theorem Regular.stressBlock_sq (hf : Regular ℓ f) (i : Fin N) (p : Wave) :
    Square (stressBlock ℓ i p f) :=
  ((hf.parallel i p).move _).long_sq i p

theorem Regular.stress_sq (hf : Regular ℓ f) (p : Wave) :
    Square (stressOperator ℓ p f) :=
  Square.sum _ fun i _ ↦ hf.stressBlock_sq i p

theorem Boson.stress (hf : Boson f) (ℓ : ℝ) (p : Wave) :
    Boson (stressOperator ℓ p f) := by
  intro σ x
  rw [stressOperator,Finset.sum_apply,Finset.sum_apply,
    ← Equiv.sum_comp σ (fun i ↦ stressBlock ℓ i p f x)]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold stressBlock
  simp only [longitudinal_eq,move,← sub_eq_add_neg]
  rw [← kick_comp σ i p,← hf σ (x - kick (σ i) p)]
  rfl

theorem stressBlock_shift (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) (x : Config N) :
    4 * stressBlock ℓ i p f (x + kick i p) =
      (velocity ℓ p (x i)^2 - energy ℓ p^2) * f x := by
  unfold stressBlock
  simp only [longitudinal_eq,move,add_neg_cancel_right,Pi.add_apply,kick_same,twiceDot_add,
    twiceDot_self,velocity]
  ring

theorem stressBlock_swap (ℓ : ℝ) (i : Fin N) (p : Wave) (f g : Amp N) (x : Config N) :
    stressBlock ℓ i p f (x + kick i p) * g (x + kick i p) =
      f x * stressBlock ℓ i (-p) g x := by
  unfold stressBlock
  simp only [longitudinal_eq,move,kick_neg,neg_neg,add_neg_cancel_right,
    twiceDot_neg_left]
  ring

theorem kineticStress_op (hf : Regular ℓ f) (hg : Square g) (p : Wave) :
    kineticStress ℓ p f g = 4 * dot g (stressOperator ℓ p f) := by
  rw [kineticStress,stressOperator,Square.dot_sum _ hg (fun i _ ↦ hf.stressBlock_sq i p),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [dot_eq,← tsum_shift (fun x ↦ g x * stressBlock ℓ i p f x) (kick i p),← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [← stressBlock_shift ℓ i p f x]
  ring

theorem stressOperator_adjoint (hf : Regular ℓ f) (hg : Regular ℓ g) (p : Wave) :
    dot g (stressOperator ℓ p f) = dot f (stressOperator ℓ (-p) g) := by
  rw [stressOperator,stressOperator,Square.dot_sum _ hg.domain.1 (fun i _ ↦ hf.stressBlock_sq i p),
    Square.dot_sum _ hf.domain.1 (fun i _ ↦ hg.stressBlock_sq i (-p))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_swap,dot_eq,dot_eq,
    ← tsum_shift (fun x ↦ stressBlock ℓ i p f x * g x) (kick i p)]
  exact tsum_congr (stressBlock_swap ℓ i p f g)

end CoulombBEC
