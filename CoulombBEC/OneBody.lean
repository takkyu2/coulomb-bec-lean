module

public import CoulombBEC.LocalLimit
public import CoulombBEC.Phase

/-!
# The one-body density matrix at bounded physical separations in arbitrary boxes
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {f : State b.N}

theorem local_formula (h : Ground b ψ) (hf : ComplexGround b f) (y : Space) :
    (∑' p, (1 - Real.cos (inner ℝ y (point (mesh b.side) p))) *
      (occupations f p - reference b.side p)) / b.volume =
      coherenceDifference b ψ (shiftBy b.side y) := by
  obtain ⟨a,c,hac,ha,hc⟩ := hf.coefficients h
  have he := h.coherence_sum (shiftBy b.side y)
  rw [← he.tsum_eq,← tsum_div_const]
  refine tsum_congr fun p ↦ ?_
  rw [waveCos_eq,shiftBy_phase,Complex.exp_ofReal_mul_I_re,particleDifference,mul_div_assoc]
  by_cases hp : p = 0
  · subst p
    have hx : point (mesh b.side) 0 = 0 := by ext; simp [point]
    simp [hx]
  simp only [occupations,ha,hc,outside,ite_eq_right hp,occupation_scale,← add_mul,hac,one_mul]

theorem local_one_body {ι : Type*} {l : Filter ι} {B : ι → Box}
    {u : (i : ι) → State (B i).N} {y : ι → Space} {L : ℝ}
    (h : ∀ i, ComplexGround (B i) (u i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hy : ∀ᶠ i in l, ‖y i‖ ≤ L) :
    Tendsto (fun i ↦ (∑' p, (1 - Real.cos (inner ℝ (y i) (point (mesh (B i).side) p))) *
      (occupations (u i) p - reference (B i).side p)) / (B i).volume) l (𝓝 0) := by
  choose ψ hψ using fun i ↦ ground_exists (B i)
  have hc : ∀ᶠ i in l, ChordBound (B i).side (shiftBy (B i).side (y i)) (L^2) := by
    filter_upwards [hy] with i hi
    exact fun p ↦ (shiftBy_chord _ _ p).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hi _) (energy_nonneg _ _))
  exact (coherence_limit hψ hl hd (sq_nonneg _) hc).congr' (Eventually.of_forall fun i ↦
    (local_formula (hψ i) (h i) (y i)).symm)

end CoulombBEC
