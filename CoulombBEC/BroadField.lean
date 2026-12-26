module

public import CoulombBEC.HighTrace
public import CoulombBEC.Electric

/-!
# Sampling an arbitrary band with growth of degree four before the Coulomb sum
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P : ℝ} {t : Finset Wave}

def probeRate := 1 + fieldConstant + 6

theorem probeRate_pos : 0 < probeRate := by
  have := fieldConstant_pos
  unfold probeRate
  positivity

theorem Ground.broad_field (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 1 ≤ P) (c : Wave → ℝ) :
    fieldPower t c ψ ≤ pairConstant P * (b.N:ℝ)^2 * (∑ p ∈ t, c p ^ 2) +
      64 * b.N * P^2 * (probeRate * P^2) * ∑ p ∈ t,mass (modeField c ψ p) := by
  have hp := zero_lt_one.trans_le hP
  obtain ⟨d,hdc,hc,hz⟩ := field_max h.1 ht hp c
  have hg := h.max_field_grad hl hd ht hp hdc hz
  have hu := h.bottom.broad_dual hl hd hP ht (u := modeField d ψ)
    (fun p _ ↦ (h.1.density p).scalar _) (h.1.tagged t d) (probeRate * P^2)
  change 2*(probeRate * P^2) * (∑ i, dot (taggedField t d ψ i) (taggedField t d ψ i)) ≤ _ at hu
  simp only [dot_self,sum_add_distrib,← mul_sum] at hu
  have hm : (∑ p ∈ t, mass (modeField d ψ p)) ≤ ∑ p ∈ t, mass (modeField c ψ p) := by
    refine sum_le_sum fun p _ ↦ ?_
    rw [modeField,modeField,mass_scale,mass_scale]
    refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hdc p) 2
  have hs := mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 64*(b.N:ℝ)*P^2*(probeRate*P^2)^2)
  have hn : 0 ≤ fieldPower t d ψ := sum_nonneg fun _ _ ↦ mass_nonneg _
  have hb := mul_nonneg (mul_nonneg (pairConstant_pos P).le (sq_nonneg (b.N:ℝ)))
    (sum_nonneg (s := t) fun p _ ↦ sq_nonneg (c p))
  refine hc.trans ?_
  apply (mul_le_mul_iff_right₀ (mul_pos probeRate_pos (pow_pos hp 2))).mp
  simp only [probeRate,fieldPower] at hu hg hs hn ⊢
  have := fieldConstant_pos
  linear_combination hu + hg + hs + P^2 * hn + (1+fieldConstant)*P^2*hb

end CoulombBEC
