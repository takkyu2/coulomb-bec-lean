module

public import CoulombBEC.CurrentShift
public import CoulombBEC.PairSeries

/-!
# Pair contribution to the current double commutator
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N} {i j : Fin N}

/-- Ordered two-current product. The commutator includes the adjoint sign. -/
def second (ℓ : ℝ) (p : Wave) (f : Amp N) := current ℓ (-p) (current ℓ p f)

theorem Regular.second (hf : Regular ℓ f) (p : Wave) : Square (second ℓ p f) :=
  (hf.current p).current _

theorem Boson.second (hf : Boson f) (ℓ : ℝ) (p : Wave) : Boson (second ℓ p f) :=
  (hf.current ℓ p).current ℓ _

theorem corr_dot (f g : Amp N) (u : Config N) : corr f g u = dot f (move u g) := by
  rw [dot_eq]
  rfl

theorem shifted_adjoint (hf : Domain ℓ f) {g : Amp N} (hg : Domain ℓ g)
    (v : Config N) (p : Wave) :
    dot f (shiftCurrent ℓ v (-p) g) =
      corr f (current ℓ (-p) g) v + corr (current ℓ p f) g v := by
  have hm := hg.move v
  rw [shiftCurrent, hf.square.dot_sub (g := move v (current ℓ (-p) g)) ((hg.current _).move v) (hm.current _),
    corr_dot, corr_dot, current_adjoint hf hm, sub_eq_add_neg]

theorem shift_pair_domain (hij : i ≠ j) (hf : Domain ℓ f) (p q : Wave) :
    Domain ℓ (shiftCurrent ℓ (transfer i j q) (-p) f) := by
  rw [shiftCurrent_pair hij]
  exact ((hf.move _).scalar _).add ((hf.move _).scalar _)

theorem current_corr (hij : i ≠ j) (hf : Regular ℓ f) (p q : Wave) :
    corr (current ℓ p f) (current ℓ p f) (transfer i j q) +
    corr (current ℓ (-p) f) (current ℓ (-p) f) (transfer i j q) +
    corr f (second ℓ p f) (transfer i j q) +
    corr (second ℓ (-p) f) f (transfer i j q) =
      twiceDot ℓ p q ^ 2 *
        (corr f f (transfer i j (q + p)) + corr f f (transfer i j (q - p)) -
          2 * corr f f (transfer i j q)) := by
  have hd := hf.domain
  let v := transfer i j q
  have hx := shift_pair_domain hij hd p q
  have h1 := hf.current p
  have h2 := hf.current (-p)
  have he := congrArg (dot f) (double_shiftCurrent hij ℓ p q f)
  have hs : Square (shiftCurrent ℓ v (-p) (current ℓ p f)) :=
    ((h1.current _).move v).sub ((h1.move v).current _)
  rw [hd.square.dot_sub hs (hx.current _), shifted_adjoint hd h1,
    dot_swap _ (current ℓ p (shiftCurrent _ _ _ _)), current_adjoint hx hd, dot_swap
      (shiftCurrent _ _ _ _), shifted_adjoint h2 hd, dot_mul,
    dot_sub hd ((hd.move _).add (hd.move _)) ((hd.move _).scalar _),
    dot_add hd (hd.move _) (hd.move _), dot_mul] at he
  simp only [second, neg_neg, corr_dot] at he ⊢
  linarith

theorem current_pairs (hf : Regular ℓ f) (p q : Wave) :
    pairs (current ℓ p f) (current ℓ p f) q +
    pairs (current ℓ (-p) f) (current ℓ (-p) f) q +
    pairs f (second ℓ p f) q +
    pairs (second ℓ (-p) f) f q =
      twiceDot ℓ p q ^ 2 *
        (pairs f f (q + p) + pairs f f (q - p) - 2 * pairs f f q) := by
  simp only [pairs, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  simpa only [ite_eq_right hij] using current_corr hij hf p q

end CoulombBEC
