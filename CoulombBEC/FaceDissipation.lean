module

public import CoulombBEC.RelativeError
public import CoulombBEC.LocalRecovery

/-!
# Self-transfer estimate with all volume dependence explicit
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [AddCommGroup A] [Fintype A] {u : A → ℝ} {f : Family N A → ℝ}

def driftRemainder (M K L δ C d : ℝ) :=
  M*δ + (M*δ+δ)*L + (M*C+2*K*δ)^2 * (M*4) / δ / d

theorem dissipation_rate {M K L δ C d U : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hC : 0 ≤ C) (hU : 0 ≤ U) (hK : U/N ≤ K/d)
    {R : Family N A → Prop} (h : Cut R u u M) (hu : (𝔼 x,u x) = 1)
    (hb : ∀ x, u x ≤ U) (hf : ∀ Y x, f (Y+fun _ ↦ x) = f Y) (hs : rms f ≤ 2)
    (ha : CoversSteps u f δ (C/d) (δ/d))
    (hj : ∀ r, validStep u r → distance f r ≤ L/d) :
    square (shift u u (restrict R f) - restrict R f) ≤
      2 * (variation u f + driftRemainder M K L δ C d / d) := by
  obtain ⟨a,h1,h2⟩ := ha.fitted hδ.le (div_nonneg hC hd.le) h.start hu hf
  have h3 := jump_uniform h.start hu hf hj
  have hm := h.positive
  apply (reconstitute R hu f).trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply add_le_add le_rfl
  apply (h.dissipate_bound hu hs hb h1 hδ).trans
  have hv := pow_le_pow_left₀ (by positivity)
    (add_le_add (le_refl (M*(C/d))) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hK zero_le_two) hδ.le)) 2
  exact (add_le_add (mul_le_mul_of_nonneg_left h2 hm) (add_le_add
    (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ M*δ+δ))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv hδ.le)
      (by positivity : 0 ≤ M*4)))).trans_eq (by unfold driftRemainder; ring)

end Turn

end CoulombBEC
