module

public import CoulombBEC.ElectricDerivative

/-!
# Asymptotic isometry at the particles using the third moment
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {t : Finset Wave} {c : Wave → ℝ} {P R : ℝ}

def empiricalError (P R d A : ℝ) :=
  cubicRate P / d + fieldDirichlet P / (2*R) + 8*R * diffLoad P d A

theorem Ground.sharp_field (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) (hR : 0 < R) :
    fieldPower t c ψ ≤ (b.N:ℝ)^2 * (∑ q ∈ t, c q^2 * targetS b.side q) +
      (b.N:ℝ)^2 * b.volume * empiricalError P R b.density (chargeError b ψ) := by
  have hh := h.bottom.trace_dual hl hd (t := t) (fun p _ ↦ h.diff_domain c p) (h.1.tagged t c) R
  have ha := hh.trans (add_le_add (h.electric_form hl hd ht hP hc)
    (mul_le_mul_of_nonneg_left (h.diff_load hd ht hP hz hc) (by positivity)))
  have hb := (abs_le.mp (h.cubic_total hd ht hP hz hc)).2
  rw [h.cubic_eq t c,empiricalError]
  apply (mul_le_mul_iff_right₀ (show 0 < 2*R by positivity)).mp
  linear_combination (norm := (field_simp;ring_nf;exact le_rfl)) ha + (2*R)*hb

end CoulombBEC
