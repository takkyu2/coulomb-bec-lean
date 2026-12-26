module

public import CoulombBEC.ForceSplit

/-!
# Identification with the interaction part of the acceleration, with both label orientations
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {b : Box}

def forceProduct (ℓ : ℝ) (p q : Wave) (f g : Amp N) :=
  pairs (current ℓ p f) g q + pairs f (current ℓ (-p) g) q

theorem Domain.pairAt (hf : Domain ℓ f) (p q : Wave) : Domain ℓ (CoulombBEC.pairAt p q f) :=
  Domain.sum _ fun _ _ ↦ Domain.sum _ fun _ _ ↦ hf.move _

theorem pair_exchange (p q : Wave) (i j : Fin N) :
    pairFreq p (j,i,-q) = transfer i j q - kick j p := by
  simp [pairFreq,transfer]
  abel

theorem current_transfer (ℓ : ℝ) (p q : Wave) (f : Amp N) (i j : Fin N) :
    shiftCurrent ℓ (transfer i j q) p f =
    twiceDot ℓ p q • (move (pairFreq p (i,j,q)) f - move (pairFreq p (j,i,-q)) f) := by
  by_cases h : i = j
  · simp [h,pairFreq,shiftCurrent]
  rw [pair_exchange,shiftCurrent_two h]
  · simp [h,pairFreq,sub_eq_add_neg]
  exact fun k h₁ h₂ ↦ by simp [transfer,h₁,h₂]

theorem force_product_pair (hf : Domain ℓ f) (hg : Domain ℓ g) (p q : Wave) (i j : Fin N) :
    (if i = j then 0 else corr g (current ℓ p f) (transfer i j q)) +
    (if i = j then 0 else corr (current ℓ (-p) g) f (transfer i j q)) =
    twiceDot ℓ p q * (dot g (move (pairFreq p (i,j,q)) f) -
        dot g (move (pairFreq p (j,i,-q)) f)) := by
  by_cases h : i = j
  · simp [h,pairFreq]
  have he := shifted_adjoint hg hf (transfer i j q) (-p)
  rw [neg_neg,current_transfer,dot_mul,dot_sub hg (hf.move _) (hf.move _)] at he
  simpa only [ite_eq_right h] using he.symm

theorem force_product_eq (hf : Domain ℓ f) (hg : Domain ℓ g) (p q : Wave) :
    forceProduct ℓ p q f g =
    twiceDot ℓ p q * (dot g (pairAt p q f) - dot g (pairAt p (-q) f)) := by
  have he (u : Wave) : dot g (pairAt p u f) =
      ∑ i : Fin N, ∑ j : Fin N, dot g (move (pairFreq p (i,j,u)) f) := by
    rw [pairAt,dot_sum _ hg (fun i _ ↦ Domain.sum _ (fun j _ ↦ hf.move _))]
    exact sum_congr rfl fun i _ ↦ dot_sum _ hg (fun j _ ↦ hf.move _)
  rw [forceProduct,pairs_swap (current _ _ _) g,pairs_swap f (current _ _ _),
    he,he,sum_comm (f := fun i j ↦ dot g (move (pairFreq p (i,j,-q)) f))]
  simp only [pairs,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ force_product_pair hf hg p q i j

theorem sum_flip_ball (b : Box) (P : ℝ) (F : Wave → ℝ) :
    ∑ q ∈ waveBall b P, F (-q) = ∑ q ∈ waveBall b P, F q := by
  have he (q : Wave) (hq : q ∈ waveBall b P) : -q ∈ waveBall b P := by simpa using hq
  exact sum_bij' (fun q _ ↦ -q) (fun q _ ↦ -q) he he (fun q _ ↦ neg_neg q)
    (fun q _ ↦ neg_neg q) (fun _ _ ↦ rfl)

end CoulombBEC
