module

public import CoulombBEC.FiniteTailSpectrum
public import CoulombBEC.TailForceSplit

/-!
# Unconditional removal of the transfer cutoff at fixed physical volume
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {ℓ R : ℝ} {F : Wave → ℝ} {b : Box} {ψ z : Amp b.N} {p : Wave}

theorem finiteFactor_eventually (ℓ R : ℝ) (q : Wave) :
    ∀ᶠ P : ℝ in atTop, finiteFactor ℓ R P q = smoothFactor ℓ R q := by
  filter_upwards [eventually_ge_atTop (radius ℓ q)] with P hP
  exact ite_eq_left (pow_le_pow_left₀ (norm_nonneg _) hP 2)

theorem smooth_summable (hf : Summable F) (hr : 0 < R) (ℓ : ℝ) :
    Summable (fun q ↦ smoothFactor ℓ R q * F q) := by
  apply (hf.norm.mul_left (tailCost R 0)).of_norm_bounded
  intro q
  rw [norm_mul,Real.norm_eq_abs (smoothFactor _ _ _)]
  exact mul_le_mul_of_nonneg_right (smoothFactor_le hr _ _) (norm_nonneg _)

theorem finite_tsum_limit (hf : Summable F) (hr : 0 < R) (ℓ : ℝ) :
    Tendsto (fun P ↦ ∑' q, finiteFactor ℓ R P q * F q) atTop
      (𝓝 (∑' q, smoothFactor ℓ R q * F q)) := by
  refine tendsto_tsum_of_dominated_convergence (smooth_summable hf hr ℓ).norm (fun q ↦ ?_)
    (Eventually.of_forall fun P q ↦ ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [finiteFactor_eventually ℓ R q] with P hP
    rw [hP]
  · unfold finiteFactor
    split
    · exact le_rfl
    · rw [zero_mul,norm_zero]; exact norm_nonneg _

def tailResolved (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  4 * (kineticBracket b.side p ψ z +
    ∑' q, smoothFactor b.side R q * transferBracket b p ψ z q)

def tailDifference (b : Box) (R : ℝ) (p : Wave) (ψ z : Amp b.N) :=
  (∑' q, smoothFactor b.side R q * (green b.side q * forceProduct b.side p q ψ z / (4*b.N))) -
    dot z (densityMode p ψ)

theorem finiteResolved_limit (hf : Regular b.side ψ) (hz : Regular b.side z)
    (hr : 0 < R) (p : Wave) :
    Tendsto (fun P ↦ finiteResolved b R P p ψ z) atTop (𝓝 (tailResolved b R p ψ z)) := by
  have ht := finite_tsum_limit (transferBracket_sum hf hz p).summable hr b.side
  simp_rw [finite_bracket hf hz] at ht
  exact (ht.const_add _).const_mul _

theorem finiteForce_limit (hf : Regular b.side ψ) (hz : Domain b.side z)
    (hr : 0 < R) (p : Wave) :
    Tendsto (fun P ↦ dot z (finiteForce b R P p ψ)) atTop
      (𝓝 (∑' q, smoothFactor b.side R q *
        (green b.side q * forceProduct b.side p q ψ z / (4*b.N)))) := by
  have ht := finite_tsum_limit (forceForm_sum hf hz p).summable hr b.side
  simp_rw [finite_product hf.domain hz] at ht
  exact ht

end CoulombBEC
