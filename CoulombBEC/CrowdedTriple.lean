module

public import CoulombBEC.CrowdedDiagonal
public import CoulombBEC.IntegralBudget

/-!
# Integrating the diagonal force bound against a physical ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {δ : ℝ} {i j k : Fin b.N}

def thirdCost (ℓ δ : ℝ) := marginalConstant 3 * ((8*π+64) * δ / ℓ^3)^2

theorem thirdCost_nn (ℓ δ : ℝ) : 0 ≤ thirdCost ℓ δ :=
  mul_nonneg (marginalConstant_nn 3) (sq_nonneg _)

theorem small_ball_cost (hl : 0 < b.side) (hδ : 0 < δ) (hs : δ ≤ b.side/8) :
    IntBudget volume (ballKernel b.side δ 0) ((8*π+64) * δ / b.side^3) := by
  have hu : δ < b.side/2 := by linarith
  refine ⟨ballKernel_int hl hδ hu 0,?_⟩
  rw [ballKernel_integral hl hδ hu,ballMass]
  norm_num
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hδ.le)
    (by positivity)

theorem Ground.near_triple (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hδ : 0 < δ) (hs : δ ≤ b.side/8)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {g : Site → ℝ} (hg : ∀ y, 0 ≤ g y)
    (hb : IntBudget volume g ((8*π+64) * δ / b.side^3)) :
    IntBudget (positionLaw F) (fun X ↦ ballKernel b.side δ 0 (relativeSite i j X) *
      g (relativeSite i k X)) (thirdCost b.side δ) := by
  have hp := b.side_pos
  have hm := small_ball_cost (b := b) hp hδ hs
  obtain ⟨hi,he⟩ := h.triple_test hl hd hF hij hik hjk (hm.1.mul_prod hb.1)
    (fun z ↦ mul_nonneg (ballKernel_nn _ _ _ _) (hg _))
  rw [integral_prod_mul] at he
  exact ⟨hi,he.trans (mul_le_mul_of_nonneg_left (by
    rw [sq]
    exact mul_le_mul hm.2 hb.2 (integral_nonneg hg) (by positivity))
    (marginalConstant_nn 3))⟩

theorem Ground.gated_diagonal (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hδ : 0 < δ) (hs : δ ≤ b.side/8)
    (hij : i ≠ j) :
    IntBudget (positionLaw F) (fun X ↦ gatedForce b.side δ i j X ^ 2)
      (crowdCoeff * (b.N * thirdCost b.side δ)) := by
  have hp := b.side_pos
  have hh (k : Fin b.N) (hk : k ∈ spectators i j) := h.near_triple hl hd hF hδ hs hij
    (mem_spectators.mp hk).2.symm (mem_spectators.mp hk).1.symm (spectatorKernel_nn _ _)
    (spectatorKernel_integral hp hδ (by linarith))
  have hc : ((spectators i j).card:ℝ) ≤ b.N := by
    exact_mod_cast (card_le_univ (spectators i j)).trans (le_of_eq (Fintype.card_fin _))
  have hw := (IntBudget.repeated hh).weaken (mul_le_mul_of_nonneg_right hc (thirdCost_nn _ _))
  exact (hw.scale (show 0 ≤ crowdCoeff by unfold crowdCoeff; norm_num)).mono
    ((gatedForce_meas hp δ i j).pow_const 2) (fun _ ↦ sq_nonneg _) (gatedForce_sq hp hs i j)

end CoulombBEC
