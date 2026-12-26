module

public import CoulombBEC.StressIdentity

/-!
# A single point-charge Fourier transfer in the divergence-form stress
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

def stressFlux (ℓ : ℝ) (i : Fin N) (p : Wave) (f g : Amp N) (u : Config N) :=
  dot (move (kick i p) (longitudinal ℓ i p g)) (move u f) +
    dot (move (kick i p) g) (move u (longitudinal ℓ i p f))

theorem block_commutator (hf : Regular ℓ f) (hg : Regular ℓ g) (i : Fin N) (p : Wave)
    (u : Config N) :
    corr g (stressBlock ℓ i p f) u - corr (stressBlock ℓ i (-p) g) f u =
      twiceDot ℓ p (u i)/2 * stressFlux ℓ i p f g u := by
  have h1 := product_summable hg.domain.1 ((hf.stressBlock_sq i p).move u)
  have h2 := product_summable (hg.stressBlock_sq i (-p)) (hf.domain.square.move u)
  have h3 : Summable (fun x ↦ g (x + kick i p) * stressBlock ℓ i p f (x + kick i p + u)) :=
    (Equiv.addRight (kick i p)).summable_iff.mpr h1
  have h4 : Summable (fun x ↦ move (kick i p) (longitudinal ℓ i p g) x * move u f x) :=
    product_summable ((hg.domain.long_sq i p).move (kick i p)) (hf.domain.square.move u)
  have h5 : Summable (fun x ↦ move (kick i p) g x * move u (longitudinal ℓ i p f) x) :=
    product_summable (hg.domain.square.move (kick i p)) ((hf.domain.long_sq i p).move u)
  rw [corr,corr,← tsum_shift (fun x ↦ g x * stressBlock ℓ i p f (x+u)) (kick i p),
    ← h3.tsum_sub h2,stressFlux,dot_eq,dot_eq,← h4.tsum_add h5,← tsum_mul_left]
  refine tsum_congr fun x ↦ ?_
  rw [add_right_comm x (kick i p) u]
  simp only [stressBlock,longitudinal_eq,move,add_neg_cancel_right,kick_neg,neg_neg,
    twiceDot_neg_left,Pi.add_apply,twiceDot_add]
  ring

theorem stress_commutator (hf : Regular ℓ f) (hg : Regular ℓ g) (p : Wave) (u : Config N) :
    corr g (stressOperator ℓ p f) u - corr (stressOperator ℓ (-p) g) f u =
      ∑ i, twiceDot ℓ p (u i)/2 * stressFlux ℓ i p f g u := by
  have he (a b : Amp N) : corr a b u = dot a (move u b) := by rw [dot_eq]; rfl
  have hs : move u (stressOperator ℓ p f) = ∑ i, move u (stressBlock ℓ i p f) := by
    ext x
    simp only [move,stressOperator,Finset.sum_apply]
  rw [he,he,hs,dot_swap (stressOperator _ _ _),stressOperator,
    Square.dot_sum _ hg.domain.1 (v := fun i ↦ move u (stressBlock ℓ i p f)) (fun i _ ↦ (hf.stressBlock_sq i p).move u),
    Square.dot_sum _ (show Square (move u f) from hf.domain.square.move u) (fun i _ ↦ hg.stressBlock_sq i (-p)),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_swap (move u f),← he,← he]
  exact block_commutator hf hg i p u

def fluxModes (ℓ : ℝ) (p : Wave) (f g : Amp N) (q : Wave) :=
  ∑ i, ∑ j, stressFlux ℓ i p f g (transfer i j q)

theorem pair_commutator (hf : Regular ℓ f) (hg : Regular ℓ g) (p q : Wave) :
    pairs g (stressOperator ℓ p f) q - pairs f (stressOperator ℓ (-p) g) q =
      twiceDot ℓ p q/2 * (fluxModes ℓ p f g q - fluxModes ℓ p f g (-q)) := by
  rw [pairs_swap f, pairs,pairs,fluxModes,fluxModes,
    sum_comm (f := fun i j ↦ stressFlux ℓ i p f g (transfer i j (-q))),
    ← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have he : transfer j i (-q) = transfer i j q := by simp [transfer]; abel
  rw [he]
  by_cases hij : i = j
  · simp [hij]
  rw [ite_eq_right hij,ite_eq_right hij,stress_commutator hf hg]
  have ht (a k : Fin N) :
      twiceDot ℓ p (kick a q k) = if k = a then twiceDot ℓ p q else 0 := by
    by_cases h : k = a
    · simp [h]
    · simp [h]
  simp only [transfer,Pi.sub_apply,twiceDot_sub,ht,sub_div,sub_mul,sum_sub_distrib,
    ite_div,zero_div,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  ring

end CoulombBEC
