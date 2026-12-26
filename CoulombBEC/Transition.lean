module

public import CoulombBEC.Translation
public import CoulombBEC.Labels

/-!
# Labelled one-body transitions and their commutators
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

def transition (w : Wave → ℝ) (p : Wave) (f : Amp N) : Amp N :=
  fun x ↦ ∑ i, w (x i) * f (x + kick i p)

def stepAt (k p : Wave) (f : Amp N) (i : Fin N) : Amp N :=
  fun x ↦ tick (x i) k * f (x + kick i p)

def hop (k p : Wave) (f : Amp N) := transition (fun r ↦ tick r k) p f

theorem hop_sum (k p : Wave) (f : Amp N) : hop k p f = ∑ i, stepAt k p f i := by
  ext x
  simp only [hop, transition, Finset.sum_apply, stepAt]

theorem density_transition (p : Wave) (f : Amp N) :
    densityMode p f = transition (fun _ ↦ 1) (-p) f := by
  ext x
  simp [densityMode, transition, sub_eq_add_neg]

theorem Domain.stepAt (hf : Domain ℓ f) (k p : Wave) (i : Fin N) :
    Domain ℓ (stepAt k p f i) := by
  have h := hf.shift (kick i p)
  constructor
  · refine h.1.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun x ↦ ?_
    unfold CoulombBEC.stepAt tick
    split <;> simp [sq_nonneg]
  refine h.2.of_nonneg_of_le (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)) fun x ↦ ?_
  exact mul_le_mul_of_nonneg_left (by
    unfold CoulombBEC.stepAt tick
    split <;> simp [sq_nonneg]) (free_nonneg _ _)

theorem Domain.hop (hf : Domain ℓ f) (k p : Wave) : Domain ℓ (hop k p f) := by
  rw [hop_sum]
  exact Domain.sum _ fun i _ ↦ hf.stepAt _ _ i

theorem stepAt_adjoint (f g : Amp N) (k p : Wave) (i : Fin N) :
    dot (stepAt k p f i) g = dot f (stepAt (k+p) (-p) g i) := by
  rw [dot_eq, dot_eq, ← tsum_shift (fun x ↦ f x * stepAt (k+p) (-p) g i x) (kick i p)]
  refine tsum_congr fun x ↦ ?_
  simp only [stepAt, Pi.add_apply, kick_same, kick_neg, add_neg_cancel_right, tick,
    add_left_inj]
  ring

theorem hop_adjoint (hf : Domain ℓ f) (hg : Domain ℓ g) (k p : Wave) :
    dot (hop k p f) g = dot f (hop (k+p) (-p) g) := by
  rw [hop_sum, hop_sum, dot_swap, dot_sum _ hg (fun i _ ↦ hf.stepAt _ _ i),
    dot_sum _ hf (fun i _ ↦ hg.stepAt _ _ i)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_swap, stepAt_adjoint]

theorem transition_bracket (w v : Wave → ℝ) (p : Wave) (f : Amp N) (x : Config N) :
    transition w p (transition v (-p) f) x - transition v (-p) (transition w p f) x =
      ∑ i, (w (x i) * v (x i + p) - v (x i) * w (x i - p)) * f x := by
  simp only [transition, mul_sum, kick_neg]
  rw [sum_comm (f := fun i j ↦ v (x i) * (w ((x + -kick i p) j) *
    f (x + -kick i p + kick j p))), ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib, sum_eq_single i]
  · simp only [Pi.add_apply, Pi.neg_apply, kick_same, add_neg_cancel_right, neg_add_cancel_right,
      sub_eq_add_neg]
    ring
  · intro j _ hj
    simp only [Pi.add_apply, Pi.neg_apply, kick_other hj, kick_other hj.symm, neg_zero,
      add_zero, show x + -kick j p + kick i p = x + kick i p + -kick j p by abel]
    ring
  simp

theorem extract_bracket (v : Wave → ℝ) (p : Wave) (hv : v p = 1) (f : Amp N) :
    hop 0 p (transition v (-p) f) - transition v (-p) (hop 0 p f) =
      fun x ↦ (countMode 0 x - countMode p x) * f x := by
  ext x
  rw [Pi.sub_apply, hop, hop, transition_bracket, countMode, countMode,
    ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 : tick (x i) 0 * v (x i + p) = tick (x i) 0 := by
    by_cases hi : x i = 0 <;> simp [tick,hi,hv]
  have h2 : v (x i) * tick (x i - p) 0 = tick (x i) p := by
    by_cases hi : x i = p <;> simp [tick,hi,hv,sub_eq_zero]
  rw [h1,h2]
  rfl

end CoulombBEC
