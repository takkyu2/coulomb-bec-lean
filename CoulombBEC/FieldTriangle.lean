module

public import CoulombBEC.LinearRate

/-!
# Disjoint spectral bands in the sampled electric field
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ a c M : ℝ} {f g : Amp N} {s t : Finset Wave} {u : Wave → ℝ}

theorem mass_weighted_add (hf : Domain ℓ f) (hg : Domain ℓ g) (a c : ℝ) :
    a*c * mass (f+g) ≤ (a+c) * (c * mass f + a * mass g) := by
  have h := mass_nonneg (c • f - a • g)
  rw [mass_sub (hf.scalar _) (hg.scalar _),mass_scale,mass_scale,dot_mul,dot_swap,
    dot_mul,dot_swap] at h
  rw [mass_add hf hg]
  linarith only [h]

theorem field_triangle (hf : Domain ℓ f) (hst : Disjoint s t)
    (ha : 0 < a) (hc : 0 < c)
    (hs : fieldPower s u f ≤ a^2 * M) (ht : fieldPower t u f ≤ c^2 * M) :
    fieldPower (s ∪ t) u f ≤ (a+c)^2 * M := by
  have he (i : Fin N) : taggedField (s ∪ t) u f i =
      taggedField s u f i + taggedField t u f i := by
    unfold taggedField onSites
    rw [sum_union hst]
  have h := sum_le_sum (s := univ) fun i _ ↦
    mass_weighted_add (hf.tagged s u i) (hf.tagged t u i) a c
  simp only [← he,← mul_sum,sum_add_distrib] at h
  apply (mul_le_mul_iff_right₀ (mul_pos ha hc)).mp
  apply h.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hs hc.le) (mul_le_mul_of_nonneg_left ht ha.le))
    (add_pos ha hc).le).trans_eq ?_
  ring

def FieldDecay (ℓ A : ℝ) (u : Wave → ℝ) (t : Finset Wave) :=
  ∀ p ∈ t, (u p)^2 ≤ A * green ℓ p ∧ (energy ℓ p)^5 * (u p)^2 ≤ A * green ℓ p

theorem FieldDecay.mono (h : FieldDecay ℓ a u t) (hs : s ⊆ t) : FieldDecay ℓ a u s :=
  fun p hp ↦ h p (hs hp)

theorem field_exists_dyadic (ℓ : ℝ) (t : Finset Wave) :
    ∃ n : ℕ, underRadius ℓ (2^n) t := by
  obtain ⟨r,hr⟩ := t.finite_toSet.image (radius ℓ) |>.bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r (by norm_num : (1:ℝ) < 2)
  exact ⟨n,fun p hp ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((hr (Set.mem_image_of_mem _ hp)).trans hn.le) _⟩

end CoulombBEC
