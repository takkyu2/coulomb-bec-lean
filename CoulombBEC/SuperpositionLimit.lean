module

public import CoulombBEC.Superposition

/-!
# Weighted synthesis of one-particle phases on the full, unrestricted form domain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {N : ℕ} {ℓ E : ℝ} {v : Fin N → Amp N}

theorem synth_cut (hv : ∀ i, Domain ℓ (v i)) (hℓ : 0 < ℓ) (p : Wave) :
    Tendsto (fun n ↦ mass (synth (fun i ↦ testCut ℓ n (v i)) p)) atTop
      (𝓝 (mass (synth v p))) := by
  simp only [synth_square hv,synth_square (fun i ↦ testCut_domain hℓ _ (v i))]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    core_corr (hv i) (hv j) _

theorem Bottom.synth_partial (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    {v : Fin b.N → Amp b.N} (hv : ∀ i, Domain b.side (v i)) (t : Finset Wave) :
    (∑ p ∈ t, profileW b.side p * mass (synth v p)) ≤ 16 * b.N *
      ∑ i, (shiftForm b.side E (v i) (v i) + fieldConstant * mass (v i)) := by
  have hh (n : ℕ) := h.synth_core_bound hl hd (fun i ↦ testCut_core b.side_pos (v i) n) t
  simp only [shiftForm_diag] at hh ⊢
  exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun p _ ↦
    (synth_cut hv b.side_pos p).const_mul _) ((tendsto_finsetSum _ fun i _ ↦
      ((core_form_limit b.side_pos (hv i)).sub ((core_mass (hv i)).const_mul E)).add
        ((core_mass (hv i)).const_mul fieldConstant)).const_mul _) hh

theorem Bottom.synth_bound (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    {v : Fin b.N → Amp b.N} (hv : ∀ i, Domain b.side (v i)) :
    Summable (fun p ↦ profileW b.side p * mass (synth v p)) ∧
    (∑' p, profileW b.side p * mass (synth v p)) ≤ 16 * b.N *
      ∑ i, (shiftForm b.side E (v i) (v i) + fieldConstant * mass (v i)) := by
  have hn (p : Wave) := mul_nonneg (profileW_pos b.side p).le (mass_nonneg (synth v p))
  exact ⟨summable_of_sum_le hn (h.synth_partial hl hd hv),
    Real.tsum_le_of_sum_le hn (h.synth_partial hl hd hv)⟩

end CoulombBEC
