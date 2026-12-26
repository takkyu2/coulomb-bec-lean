module

public import CoulombBEC.Bilinear
public import CoulombBEC.ComplexState

/-!
# Weak eigenvectors and stationarity under form-domain variations
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ E : ℝ} {f g : Amp N}

theorem Boson.neg (h : Boson f) : Boson (-f) := by
  simpa only [neg_one_smul] using h.scalar (-1)

theorem Boson.sub (h : Boson f) (hg : Boson g) : Boson (f - g) := by
  simpa only [sub_eq_add_neg] using h.add hg.neg

theorem Boson.sum {ι : Type*} (s : Finset ι) {v : ι → Amp N} (hv : ∀ i ∈ s, Boson (v i)) :
    Boson (∑ i ∈ s, v i) := by
  intro σ x
  rw [Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun i hi ↦ hv i hi σ x

theorem mass_add (hf : Domain ℓ f) (hg : Domain ℓ g) :
    mass (f + g) = mass f + 2 * dot f g + mass g := by
  rw [← dot_self, dot_add (hf.add hg) hf hg, dot_swap (f + g) f, dot_swap (f + g) g,
    dot_add hf hf hg, dot_add hg hf hg, dot_self, dot_self, dot_swap g f]
  ring

theorem mass_sub (hf : Domain ℓ f) (hg : Domain ℓ g) :
    mass (f - g) = mass f - 2 * dot f g + mass g := by
  rw [← dot_self, dot_sub (hf.sub hg) hf hg, dot_swap (f - g) f, dot_swap (f - g) g,
    dot_sub hf hf hg, dot_sub hg hf hg, dot_self, dot_self, dot_swap g f]
  ring

theorem shiftForm_square (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g) (E t : ℝ) :
    shiftForm ℓ E (g + t • f) (g + t • f) = shiftForm ℓ E g g +
      2 * t * shiftForm ℓ E f g + t ^ 2 * shiftForm ℓ E f f := by
  rw [shiftForm_add hℓ (hg.add (hf.scalar t)) hg (hf.scalar t), shiftForm_mul,
    shiftForm_swap _ _ (g + t • f) g, shiftForm_swap _ _ (g + t • f) f,
    shiftForm_add hℓ hg hg (hf.scalar t), shiftForm_add hℓ hf hg (hf.scalar t),
    shiftForm_mul, shiftForm_mul, shiftForm_swap _ _ g f]
  ring

theorem variational_zero (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g)
    (he : shiftForm ℓ E f f = 0)
    (h : ∀ t : ℝ, 0 ≤ shiftForm ℓ E (g + t • f) (g + t • f)) :
    shiftForm ℓ E f g = 0 := by
  by_contra hne
  have ht := h ((-shiftForm ℓ E g g - 1) / shiftForm ℓ E f g)
  rw [shiftForm_square hℓ hf hg, he, mul_zero, add_zero, mul_assoc,
    div_mul_cancel₀ _ hne] at ht
  have h0 := h 0
  simp only [zero_smul, add_zero] at h0
  linarith

variable {b : Box} {ψ : Amp b.N}

theorem Ground.nonneg (h : Ground b ψ) (g : Amp b.N) (hd : Domain b.side g) (hb : Boson g) :
    0 ≤ shiftForm b.side (form b.side ψ) g g := by
  rw [shiftForm_diag]
  exact sub_nonneg.mpr (h.2.2.2 _ hd hb)

theorem Ground.eigen (h : Ground b ψ) : Eigen b (form b.side ψ) ψ := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun g hd hb ↦ variational_zero b.side_pos h.1 hd ?_ ?_⟩
  · rw [shiftForm_diag, h.2.2.1, mul_one, sub_self]
  exact fun t ↦ h.nonneg _ (hd.add (h.1.scalar t)) (hb.add (h.2.1.scalar t))

theorem Eigen.energy (h : Eigen b E ψ) : form b.side ψ = E := by
  have h0 := h.2.2.2 _ h.1 h.2.1
  rw [shiftForm_diag, h.2.2.1, mul_one] at h0
  exact sub_eq_zero.mp h0

theorem Eigen.pairing (h : Eigen b E ψ) (e : ℝ) (g : Amp b.N) (hd : Domain b.side g)
    (hb : Boson g) : shiftForm b.side e ψ g = (E - e) * dot ψ g := by
  have h0 := h.2.2.2 _ hd hb
  unfold shiftForm at h0 ⊢
  linarith

theorem Eigen.orthogonal {φ : Amp b.N} {E' : ℝ} (h : Eigen b E ψ) (h' : Eigen b E' φ)
    (hne : E ≠ E') : dot ψ φ = 0 := by
  have hh := h.pairing E' φ h'.1 h'.2.1
  rw [shiftForm_swap, h'.2.2.2 _ h.1 h.2.1] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr hne)

end CoulombBEC
