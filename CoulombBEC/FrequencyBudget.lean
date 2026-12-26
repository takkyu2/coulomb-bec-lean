module

public import CoulombBEC.DilatedSlope
public import CoulombBEC.ClosedTail

/-!
# A single scaling factor for both regular spectral costs
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

structure Lens (b : Box) (p : Wave) (R r : ℝ) : Prop where
  large : 1 ≤ r
  positive : 0 < R
  band : energy b.side p ≤ r^2

theorem Lens.pos (w : Lens b p R r) : 0 < r := zero_lt_one.trans_le w.large
theorem Lens.size (w : Lens b p R r) : 0 < R/r := div_pos w.positive w.pos

def resolved (b : Box) (R r : ℝ) (p : Wave) (ψ : Amp b.N) :=
  32 * (energy b.side p * kineticBudget b ψ p +
    4 * energy b.side p * (energy b.side p / r^2 * smoothSize R) * b.volume * sampleRate r)

def mismatch (b : Box) (R r : ℝ) (p : Wave) :=
  96 * ridge R r (energy b.side p) * b.volume * sampleRate r +
    2 * (energy b.side p * (R/r)^2 * coreError)^2 * (b.N * energy b.side p)

theorem resolved_nn (h : Ground b ψ) (w : Lens b p R r) :
    0 ≤ resolved b R r p ψ := by
  have := energy_nonneg b.side p
  have := (hessian_bounds h).1
  have := fourth_nonnegative b ψ
  have := kinetic_nonneg b.side ψ
  have := b.vol_pos
  have := sampleRate_pos w.pos
  have := smoothSize_pos R
  unfold resolved kineticBudget
  positivity

variable (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (w : Lens b p R r)

include h hl hd w

theorem bracket (hp : p ≠ 0) (hz : Domain b.side z) (P : ℝ) :
    finiteBracket b (R/r) P p ψ z ^ 2 ≤ shiftForm b.side (form b.side ψ) z z *
      (4 * energy b.side p * (energy b.side p / r^2 * smoothSize R) * b.volume * sampleRate r) := by
  have hn := b.num_pos
  have ht := energy_nonneg b.side p
  have hc := h.dilated_tail hl hd w.large
    (mul_pos (div_pos (energy_pos b.side_pos hp) (sq_pos_of_pos w.pos)) (smoothSize_pos R))
    (project_cap b.side_pos w.positive w.pos p P (waveBall b P))
  rw [finiteBracket,div_pow,div_le_iff₀ (by positivity)]
  refine (stressTrace_bound h hz p _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg ht (h.bottom.nonneg hz))).trans_eq ?_
  unfold dilatedScale
  ring

theorem rest (hp : p ≠ 0) (hP : (radius (r*b.side) p)⁻¹ ≤ (P/r)^2) :
    shiftForm b.side (form b.side ψ) (finiteRest b (R/r) P p ψ) (finiteRest b (R/r) P p ψ) ≤
      48 * ridge R r (energy b.side p) * b.volume * sampleRate r := by
  have hn := b.num_pos
  have hh (a : Fin 3) := h.dilated_tail hl hd w.large (ridge_pos R w.pos (energy_pos b.side_pos hp))
    (slope_cap b.side_pos w.positive w.pos hp w.band hP a (t:=forceModes b P p) (by simp [forceModes]))
  rw [h.finite_rest_form,div_le_iff₀ (by positivity : 0 < (b.N:ℝ)^2)]
  refine (sum_le_sum (s := univ) fun a _ ↦ hh a).trans_eq ?_
  simp [dilatedScale]
  ring

end Zoom

end CoulombBEC
