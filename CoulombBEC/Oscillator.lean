module

public import CoulombBEC.Transition

/-!
# Condensate transfer identities for arbitrary form-domain states
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem step_mass (f : Amp N) (p : Wave) (i : Fin N) :
    mass (stepAt 0 p f i) = ∑' x, tick (x i) p * f x ^ 2 := by
  rw [← tsum_shift (fun x ↦ tick (x i) p * f x ^ 2) (kick i p)]
  refine tsum_congr fun x ↦ ?_
  simp only [stepAt, Pi.add_apply, kick_same, tick, add_eq_right]
  split <;> simp

theorem tick_series (hf : Domain ℓ f) (p : Wave) (i : Fin N) :
    Summable (fun x ↦ tick (x i) p * f x ^ 2) := by
  refine hf.1.of_nonneg_of_le (fun _ ↦ mul_nonneg (tick_nonneg _ _) (sq_nonneg _)) fun x ↦ ?_
  unfold tick
  split <;> simp [sq_nonneg]

theorem sum_amp_bound {ι : Type*} [Fintype ι] {u : ι → Amp N} (h : ∀ i, Domain ℓ (u i)) :
    mass (∑ i, u i) ≤ Fintype.card ι * ∑ i, mass (u i) := by
  have hs := Domain.sum (univ : Finset ι) (fun i _ ↦ h i)
  have hm := (summable_sum (s := univ) (fun i _ ↦ (h i).1)).mul_left (Fintype.card ι : ℝ)
  rw [mass, show (∑ i, mass (u i)) = ∑' x, ∑ i, u i x ^ 2 from
    (Summable.tsum_finsetSum (s := univ) fun i _ ↦ (h i).1).symm, ← tsum_mul_left]
  refine hs.1.tsum_le_tsum ?_ hm
  intro x
  simp only [Finset.sum_apply]
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι ↦ (1:ℝ)) (fun i ↦ u i x)

theorem hop_bound (hf : Domain ℓ f) (p : Wave) :
    mass (hop 0 p f) ≤ N * occupation f p := by
  rw [hop_sum]
  refine (sum_amp_bound (fun i ↦ hf.stepAt 0 p i)).trans_eq ?_
  simp only [Fintype.card_fin, step_mass]
  rw [← Summable.tsum_finsetSum (s := univ) (fun i _ ↦ tick_series hf p i)]
  simp only [← sum_mul, occupation, countMode, tick]

theorem count_bracket {a c : Amp N} (hf : Domain ℓ f)
    (ha : Domain ℓ a) (hc : Domain ℓ c) (p : Wave)
    (he : a - c = fun x ↦ (countMode 0 x - countMode p x) * f x) :
    dot f a - dot f c = occupation f 0 - occupation f p := by
  rw [← dot_sub hf ha hc, he, dot_eq, occupation, occupation,
    ← (hf.occupation_sum _).tsum_sub (hf.occupation_sum _)]
  refine tsum_congr fun x ↦ ?_
  ring

theorem hop_comm (hf : Domain ℓ f) (p : Wave) :
    mass (hop p (-p) f) - mass (hop 0 p f) = occupation f 0 - occupation f p := by
  have he := extract_bracket (fun r ↦ tick r p) p (by simp [tick]) f
  have hh := count_bracket hf ((hf.hop p (-p)).hop 0 p)
    ((hf.hop 0 p).hop p (-p)) p he
  rw [dot_swap f, hop_adjoint (hf.hop p (-p)) hf, zero_add,
    dot_swap f, hop_adjoint (hf.hop 0 p) hf, add_neg_cancel, neg_neg] at hh
  simpa only [dot_self] using hh

theorem hop_density_comm (hf : Domain ℓ f) (p : Wave) :
    dot (hop p (-p) f) (densityMode p f) - dot (hop 0 p f) (densityMode (-p) f) =
      occupation f 0 - occupation f p := by
  have he := extract_bracket (fun _ ↦ 1) p rfl f
  rw [← density_transition, ← density_transition] at he
  have hh := count_bracket hf ((hf.density p).hop 0 p)
    ((hf.hop 0 p).density p) p he
  rw [dot_swap f, hop_adjoint (hf.density p) hf, zero_add,
    dot_swap f, density_adjoint (hf.hop 0 p) hf, dot_swap (densityMode p f)] at hh
  exact hh

theorem dot_young (hf : Domain ℓ f) (hg : Domain ℓ g) (a : ℝ) :
    4 * a * dot f g ≤ 4 * a ^ 2 * mass f + mass g := by
  have hh := mass_nonneg ((2*a) • f - g)
  rw [← dot_self, dot_sub ((hf.scalar _).sub hg) (hf.scalar _) hg, dot_mul, dot_swap _ f,
    dot_sub hf (hf.scalar _) hg, dot_swap ((2*a) • f - g) g, dot_sub hg (hf.scalar _) hg,
    dot_mul, dot_mul, dot_self, dot_self, dot_swap g f] at hh
  linarith

end CoulombBEC
