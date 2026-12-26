module

public import CoulombBEC.Double

/-!
# Reflection and ground states with an exact unsymmetrized f-sum
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

theorem Boson.reflection (hf : Boson f) : Boson (reflect f) :=
  fun σ x ↦ hf σ (-x)

theorem mass_reflect (f : Amp N) : mass (reflect f) = mass f := tsum_neg (fun x ↦ f x ^ 2)

theorem kinetic_reflect (ℓ : ℝ) (f : Amp N) : kinetic ℓ (reflect f) = kinetic ℓ f := by
  simpa only [kinetic, reflect, free_neg] using tsum_neg (fun x ↦ free ℓ x * f x ^ 2)

theorem corr_reflect (f : Amp N) (v : Config N) :
    corr (reflect f) (reflect f) v = corr f f v := by
  rw [← corr_neg f f v, corr, corr, ← tsum_neg (fun x ↦ f x * f (x + -v))]
  refine tsum_congr fun x ↦ ?_
  simp [reflect, add_comm]

theorem form_reflect (ℓ : ℝ) (f : Amp N) : form ℓ (reflect f) = form ℓ f := by
  simp only [form, kinetic_reflect, interaction, pairs, corr_reflect]

theorem density_reflect (p : Wave) (f : Amp N) :
    reflect (densityMode p f) = densityMode (-p) (reflect f) := by
  ext x
  simp only [reflect, densityMode, kick_neg]
  refine sum_congr rfl fun i _ ↦ ?_
  congr 1
  abel

theorem density_neg (p : Wave) (f : Amp N) : densityMode p (-f) = -densityMode p f := by
  ext x
  simp [densityMode, sum_neg_distrib]

theorem shiftForm_neg (ℓ E : ℝ) (f : Amp N) :
    shiftForm ℓ E (-f) (-f) = shiftForm ℓ E f f := by
  rw [← neg_one_smul ℝ f, shiftForm_mul, shiftForm_swap, shiftForm_mul]
  ring

theorem Parity.density (hf : Parity f) (ℓ E : ℝ) (p : Wave) :
    shiftForm ℓ E (densityMode (-p) f) (densityMode (-p) f) =
    shiftForm ℓ E (densityMode p f) (densityMode p f) := by
  have hh : shiftForm ℓ E (reflect (densityMode p f)) (reflect (densityMode p f)) =
      shiftForm ℓ E (densityMode p f) (densityMode p f) := by
    rw [shiftForm_diag, shiftForm_diag, mass_reflect, form_reflect]
  rw [density_reflect] at hh
  rcases hf with he | he
  · rwa [he] at hh
  rwa [he, density_neg, shiftForm_neg] at hh

variable {b : Box} {ψ : Amp b.N}

theorem Ground.reflection (h : Ground b ψ) : Ground b (reflect ψ) := by
  refine ⟨h.1.reflect, h.2.1.reflection, (mass_reflect _).trans h.2.2.1, ?_⟩
  rw [form_reflect]
  exact h.2.2.2

theorem parity_ground_exists (b : Box) : ∃ ψ, Ground b ψ ∧ Parity ψ := by
  obtain ⟨ψ, h⟩ := ground_exists b
  by_cases hz : ψ + reflect ψ = 0
  · exact ⟨ψ, h, Or.inr (eq_neg_of_add_eq_zero_right hz)⟩
  have hr := h.reflection
  have hd := h.1.add hr.1
  have hb := h.2.1.add hr.2.1
  have he : form b.side (ψ + reflect ψ) = form b.side ψ * mass (ψ + reflect ψ) := by
    apply sub_eq_zero.mp
    rw [← shiftForm_diag, shiftForm_add b.side_pos hd h.1 hr.1,
      shiftForm_swap _ _ _ ψ, shiftForm_swap _ _ _ (reflect ψ), h.eigen.2.2.2 _ hd hb]
    have hh := hr.eigen.2.2.2 _ hd hb
    rw [form_reflect] at hh
    rw [hh, add_zero]
  refine ⟨_, normalized_minimum hd hb he h.2.2.2 hz, Or.inl ?_⟩
  ext x
  simp [reflect, add_comm]

theorem signed_fsum {E : ℝ} (h : Eigen b E ψ) (hp : Parity ψ) (p : Wave) :
    shiftForm b.side E (densityMode p ψ) (densityMode p ψ) = b.N * energy b.side p := by
  linarith [h.pair_sum p, hp.density b.side E p]

end CoulombBEC
