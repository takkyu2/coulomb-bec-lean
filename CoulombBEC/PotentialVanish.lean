module

public import CoulombBEC.CoreVanish

/-!
# Removal of the small ball cutoff in the strong equation paired with any L² test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f : Amp b.N} {A G : FieldFn b.N} {R : ℝ}

theorem small_condition (b : Box) (hr : 0 < R) (hs : R < b.side/2) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ R/2 ∧ ε < b.side/2 := by
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : 0 < R/2))] with ε he h
  have hh : ε < R/2 := h
  exact ⟨he,hh.le,by linarith⟩

theorem potential_act_lp (hf : Regular b.side f) (ha : RealWave A f) {U : Site → ℝ}
    (hu : MemLp (fun z ↦ (U z:ℂ)) 2 volume) :
    MemLp (potentialAct b U A) 2 volume := by
  rw [show potentialAct b U A = _ from funext (potentialAct_eq b U A)]
  exact (memLp_finsetSum _ (fun i _ ↦ memLp_finsetSum _ (fun j hj ↦
    hf.pair_lp b.side_pos (ne_of_mem_erase hj).symm ha hu))).const_mul _

theorem potential_dom {U V : Site → ℝ} (b : Box) (h : ∀ z, |U z| ≤ V z) (X : Torus b.N) :
    |pairPotential b U X| ≤ pairPotential b V X := by
  have := b.density_pos
  rw [pairPotential,pairPotential,abs_mul,abs_of_pos (by positivity : 0 < (4*b.density)⁻¹)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ ↦ ?_)) (by positivity)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ h _)

theorem potential_vanish (b : Box) (X : Torus b.N) :
    Tendsto (fun ε ↦ pairPotential b (centeredCore b.side ε) X) (𝓝[>] 0) (𝓝 0) := by
  have hh := (tendsto_finsetSum univ fun (i : Fin b.N) _ ↦
    tendsto_finsetSum (univ.erase i) fun j _ ↦
      centered_vanish b.side_pos (relativeSite i j X)).const_mul (4*b.density)⁻¹
  simpa only [pairPotential,sum_const_zero,mul_zero] using hh

theorem matrix_vanish (hf : Regular b.side f) (ha : RealWave A f) (hg : MemLp G 2 volume) :
    Tendsto (fun ε ↦ wavePair G (potentialAct b (centeredCore b.side ε) A))
      (𝓝[>] 0) (𝓝 0) := by
  let R := b.side/4
  have hr : 0 < R := div_pos b.side_pos (by norm_num)
  have hs : R < b.side/2 := by unfold R; linarith [b.side_pos]
  let U := fun z ↦ siteCore b.side R z + ∫ x, siteCore b.side R x
  have hu : MemLp (fun z ↦ (U z:ℂ)) 2 volume := by
    simp only [U,Complex.ofReal_add]
    exact (siteCore_L2 b.side_pos hr hs).add (memLp_const _)
  have hi := ((conjugate_lp hg).integrable_mul (potential_act_lp hf ha hu)).norm
  have ht := small_condition b hr hs
  let K := fun (ε : ℝ) (X : Torus b.N) ↦ conj (G X) * potentialAct b (centeredCore b.side ε) A X
  have hm : ∀ᶠ ε in 𝓝[>] (0:ℝ), AEStronglyMeasurable (K ε) volume :=
    ht.mono fun _ h ↦ ((conjugate_lp hg).integrable_mul
      (potential_act_lp hf ha (centeredCore_L2 b.side_pos h.1 h.2.2))).aestronglyMeasurable
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᵐ X, ‖K ε X‖ ≤ ‖conj (G X)*potentialAct b U A X‖ := by
    refine ht.mono fun ε h ↦ ae_of_all _ fun X ↦ ?_
    simp only [K,potentialAct,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((potential_dom b (centered_dom b.side_pos h.1 h.2.1 hs) X).trans (le_abs_self _))
      (norm_nonneg _)) (norm_nonneg _)
  have hp (X : Torus b.N) : Tendsto (fun ε ↦ K ε X) (𝓝[>] 0) (𝓝 0) := by
    simpa only [K,potentialAct,Complex.ofReal_zero,zero_mul,mul_zero] using
      (((potential_vanish b X).ofReal.mul_const (A X)).const_mul (conj (G X)))
  have hh := tendsto_integral_filter_of_dominated_convergence _ hm hb hi (ae_of_all _ hp)
  rw [integral_zero] at hh
  exact hh

end CoulombBEC
