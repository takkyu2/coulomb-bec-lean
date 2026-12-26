module

public import CoulombBEC.CutoffDifference

/-!
# Pairing the two orientations gains a second power of the probe radius
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

def pairCost (R : ℝ) := 2 * (smoothSize R + diffCost R)

theorem pairCost_pos (R : ℝ) : 0 < pairCost R :=
  mul_pos zero_lt_two (add_pos (smoothSize_pos _) (diffCost_pos _))

theorem pair_decay (hl : 0 < ℓ) (hR : 0 < R) (hp : 0 < radius ℓ p)
    (hL : (radius ℓ p)⁻¹ ≤ L^2) (ht : energy ℓ p ≤ 1) (hq : q ≠ 0) :
    (1+energy ℓ q)^5 * energy ℓ q * energy ℓ (p-q) * finitePair ℓ R L p q ^ 2 ≤
      pairCost R * energy ℓ p ^ 2 := by
  have hx := energy_nonneg ℓ q
  have hy := energy_nonneg ℓ (p-q)
  have hz := energy_nonneg ℓ p
  by_cases he : p-q = 0
  · have := pairCost_pos R
    rw [he,energy_zero,mul_zero,zero_mul]
    positivity
  have ha := mul_le_mul
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by linarith : 1 ≤ 1+energy ℓ q) (by decide : (5:ℕ) ≤ 6))
        (sq_nonneg _)).trans (finiteFactor_le hR ℓ L q))
    (pair_projection hl hq he) (by positivity) (smoothSize_pos R).le
  have hb := mul_le_mul (diff_bound hR hp hL ht q) (projection_sq hl p (p-q))
    (by positivity) (mul_nonneg (diffCost_pos R).le hz)
  let u := (projectionK ℓ p q + projectionK ℓ p (p-q)) * finiteFactor ℓ R L q
  let v := -projectionK ℓ p (p-q) * (finiteFactor ℓ R L q - finiteFactor ℓ R L (p-q))
  have hv := sq_sum_bound u v
  have hf : finitePair ℓ R L p q = u+v := by
    unfold finitePair finiteProj u v
    ring
  rw [hf,pairCost]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  unfold u v
  linear_combination 2*ha + 2*hb

theorem improved_slope (hl : 0 < ℓ) (hr : 0 < R) (hp : 0 < radius ℓ p)
    (hL : (radius ℓ p)⁻¹ ≤ L^2) (hu : energy ℓ p ≤ 1) (a : Fin 3)
    (t : Finset Wave) (ht : 0 ∉ t) :
    FieldDecay ℓ (pairCost R * energy ℓ p ^ 2) (finiteSlope ℓ R L p a) t := by
  intro q hq
  apply decay_implies hl (show q ≠ 0 from fun h ↦ ht (h ▸ hq))
  have hv : (((q-p) a:ℝ) * mesh ℓ)^2 ≤ energy ℓ (p-q) := by
    rw [← energy_neg,neg_sub,energy_components]
    exact single_le_sum (f := fun k ↦ (((q-p) k:ℝ) * mesh ℓ)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)
  rw [finiteSlope,mul_pow]
  have := energy_nonneg ℓ q
  linear_combination pair_decay hl hr hp hL hu (show q ≠ 0 from fun h ↦ ht (h ▸ hq)) +
    (1+energy ℓ q)^5 * energy ℓ q * finitePair ℓ R L p q ^ 2 * hv

end Zoom

end CoulombBEC
