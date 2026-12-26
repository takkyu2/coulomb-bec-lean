module

public import CoulombBEC.PairCurrent

/-!
# The diagonal particle contribution to the kinetic current moment
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem grad_jet (hf : Regular ℓ f) (hg : Domain ℓ g) (i : Fin N) (p : Wave) :
    HasSum (fun x ↦ velocity ℓ p (x i) ^ 2 * f x * g (x + kick i p))
      (grad ℓ (jet ℓ i p f) g + grad ℓ f (jet ℓ i (-p) g)) := by
  have h1 := (Equiv.addRight (kick i p)).hasSum_iff.mpr ((hf.jet i p).grad_sum hg).hasSum
  have h2 := (product_summable hf.lap (hg.jet i (-p))).hasSum
  rw [grad, grad_eq ℓ f, dot_eq]
  convert h1.add h2 using 1
  ext x
  simp only [Function.comp_apply, Equiv.coe_addRight, lap, jet, kick_neg, sub_neg_eq_add,
    add_sub_cancel_right, Pi.add_apply, kick_same, velocity_flip, free_kick]
  ring

def cubic (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) (x : Config N) :=
  (velocity ℓ p (x i) ^ 3 + velocity ℓ (-p) (x i) ^ 3) * f x ^ 2

theorem jet_cancel (ℓ : ℝ) (i j : Fin N) (p : Wave) (f : Amp N) (x : Config N) :
    velocity ℓ p (x i) ^ 2 * f x * jet ℓ j p f (x + kick i p) +
    velocity ℓ (-p) ((x + transfer i j p) i) ^ 2 * f (x + transfer i j p) *
      jet ℓ j (-p) f (x + transfer i j p + kick i (-p)) =
    if i = j then cubic ℓ i p f x else 0 := by
  unfold jet
  by_cases hij : i = j
  · subst j
    simp [cubic]
    ring
  rw [show x + transfer i j p + kick i (-p) - kick j (-p) = x by
        rw [kick_neg, kick_neg, transfer]; abel,
      show x + kick i p - kick j p = x + transfer i j p by rw [add_sub_assoc]; rfl,
      ite_eq_right hij, Pi.add_apply, transfer_snd hij, Pi.add_apply, transfer_fst hij,
      velocity_flip, ← sub_eq_add_neg, velocity_out]
  ring

def gradPair (ℓ : ℝ) (i j : Fin N) (p : Wave) (f : Amp N) :=
  grad ℓ (jet ℓ i p f) (jet ℓ j p f) + grad ℓ f (jet ℓ i (-p) (jet ℓ j p f))

theorem grad_pair_hasSum (hf : Regular ℓ f) (i j : Fin N) (p : Wave) :
    HasSum (fun x ↦ if i = j then cubic ℓ i p f x else 0)
      (gradPair ℓ i j p f + gradPair ℓ i j (-p) f) := by
  have h1 := grad_jet hf (hf.jet j p) i p
  have h2 := (Equiv.addRight (transfer i j p)).hasSum_iff.mpr (grad_jet hf (hf.jet j (-p)) i (-p))
  unfold gradPair
  convert h1.add h2 using 1
  exact funext fun x ↦ (jet_cancel ℓ i j p f x).symm

theorem grad_pair_eq (hf : Regular ℓ f) (i j : Fin N) (p : Wave) :
    gradPair ℓ i j p f + gradPair ℓ i j (-p) f =
      if i = j then ∑' x, cubic ℓ i p f x else 0 := by
  rw [← (grad_pair_hasSum hf i j p).tsum_eq]
  by_cases h : i = j <;> simp [h]

theorem cubic_summable (hf : Regular ℓ f) (i : Fin N) (p : Wave) :
    Summable (cubic ℓ i p f) := by
  simpa using (grad_pair_hasSum hf i i p).summable

end CoulombBEC
