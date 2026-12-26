module

public import CoulombBEC.HighDecay
public import CoulombBEC.ComplexResponse

/-!
# Density response for all nonzero reciprocal vectors with a single density threshold
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

open MeasureTheory

theorem relative_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Box) (ψ : Amp b.N) (S : Set (Amp b.N)) (p : Wave),
      1 ≤ b.side → D ≤ b.density → Ground b ψ → Complete b S → p ≠ 0 →
        spread b ψ p S / peak b.side p^2 < ε := by
  obtain ⟨C,hC,h⟩ := Zoom.power_decay
  let P := max 1 (C/ε+1)
  have hP : 1 ≤ P := le_max_left ..
  refine ⟨P^7,one_le_pow₀ hP,fun b ψ S p hl hd hg hc hp ↦ ?_⟩
  refine (h _ _ _ _ _ hl hP hd hg hc hp).trans_lt ?_
  have hu : C/ε < P := lt_of_lt_of_le (lt_add_one (C/ε)) (le_max_right ..)
  have hpos := zero_lt_one.trans_le hP
  have hv := (le_max_left (1:ℝ) (radius b.side p))
  have hw := zero_lt_one.trans_le hv
  have ht : energy b.side p ≤ max 1 (radius b.side p)^3 :=
    (pow_le_pow_left₀ (radius_nonneg _ _) (le_max_right ..) 2).trans
      (pow_le_pow_right₀ hv (by decide))
  refine lt_of_le_of_lt (b := C/P) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) hpos]
    rw [mul_comm (P^2),← mul_assoc C]
    have ht' := energy_nonneg b.side p
    gcongr
    exact le_self_pow₀ hP (by decide)
  rw [div_lt_iff₀ hpos,mul_comm]
  exact (div_lt_iff₀ he).mp hu

theorem longitudinal_rate :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (S : Set (Amp b.N)) (p : Wave),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → Complete b S → p ≠ 0 →
        (∫ x, (x - peak b.side p)^2 ∂fSum (energy b.side p) (complexResponse b u p S)) /
            peak b.side p^2 ≤ C * energy b.side p /
              (b.density^(2/7 : ℝ) * max 1 (radius b.side p)^3) := by
  obtain ⟨C,hC,h⟩ := Zoom.power_decay
  refine ⟨C,hC,fun b u S p hl hd hu hc hp ↦ ?_⟩
  obtain ⟨ψ,hg⟩ := ground_exists b
  have he : (b.density ^ (1/7 : ℝ)) ^ 7 = b.density := by
    simpa using Real.rpow_inv_natCast_pow b.density_pos.le (show (7:ℕ) ≠ 0 by decide)
  have hx : b.density ^ (2/7 : ℝ) = (b.density^(1/7 : ℝ))^2 := by
    rw [← Real.rpow_mul_natCast b.density_pos.le]
    norm_num
  rw [hu.spectral hg,hx]
  exact h b ψ S p _ hl (Real.one_le_rpow hd (by norm_num)) he.le hg hc hp

theorem relative_concentration {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (b : Box) (u : State b.N) (S : Set (Amp b.N)) (p : Wave),
      1 ≤ b.side → D ≤ b.density → ComplexGround b u → Complete b S → p ≠ 0 →
        IsProbabilityMeasure (fSum (energy b.side p) (complexResponse b u p S)) ∧
        Integrable (fun x ↦ (x - peak b.side p)^2)
          (fSum (energy b.side p) (complexResponse b u p S)) ∧
        (∫ x, (x - peak b.side p)^2 ∂fSum (energy b.side p) (complexResponse b u p S)) /
            peak b.side p^2 < ε ∧
        ∀ δ : ℝ, 0 < δ → (fSum (energy b.side p) (complexResponse b u p S)).real
          {x | δ * peak b.side p ≤ |x - peak b.side p|} < ε / δ^2 := by
  obtain ⟨D,hD,h⟩ := relative_uniform he
  refine ⟨D,hD,fun b u S p hl hd hu hc hp ↦ ?_⟩
  obtain ⟨ψ,hg⟩ := ground_exists b
  have hw := h b ψ S p hl hd hg hc hp
  rw [hu.spectral hg]
  refine ⟨fSum_probability hg (Or.inl hg.even) hc hp,(spread_integral hg hc p).1,hw,fun δ hδ ↦ ?_⟩
  refine (spectral_window hg hc p (mul_pos hδ (peak_pos _ _))).trans_lt ?_
  rw [mul_pow,mul_comm (δ^2),← div_div]
  exact div_lt_div_of_pos_right hw (by positivity)

end CoulombBEC
