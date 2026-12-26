module

public import CoulombBEC.PotentialVanish
public import CoulombBEC.MixedIdentity

/-!
# The bubble cutoff is removable even with a varying uniformly bounded multiplier
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {f : Amp b.N} {A G : FieldFn b.N} {U : ℝ → FieldFn b.N}

def tinyPotential (b : Box) (ε : ℝ) : FieldFn b.N :=
  fun X ↦ (pairPotential b (centeredCore b.side ε) X:ℂ)

def UniformWeight (V : ℝ → FieldFn N) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    BoundedWave (V ε) ∧ ∀ X, ‖V ε X‖ ≤ C

theorem UniformWeight.star (hu : UniformWeight U) :
    UniformWeight (fun ε X ↦ conj (U ε X)) := by
  obtain ⟨C,hc,hw⟩ := hu
  exact ⟨C,hc,hw.mono fun ε h ↦ ⟨h.1.conjugated,
    fun x ↦ (Complex.norm_conj _).trans_le (h.2 x)⟩⟩

theorem tiny_right (hf : Regular b.side f) (ha : RealWave A f) (hg : MemLp G 2 volume)
    (hw : UniformWeight U) :
    Tendsto (fun ε ↦ testPair (U ε) G (tinyPotential b ε * A)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hc,hc'⟩ := hw
  let R := b.side/4
  have hr : 0 < R := div_pos b.side_pos (by norm_num)
  have hs : R < b.side/2 := by unfold R; linarith [b.side_pos]
  let V := fun z ↦ siteCore b.side R z + ∫ x, siteCore b.side R x
  have hu : MemLp (fun z ↦ (V z:ℂ)) 2 volume := by
    simp only [V,Complex.ofReal_add]
    exact (siteCore_L2 b.side_pos hr hs).add (memLp_const _)
  have hi := ((conjugate_lp hg).integrable_mul (potential_act_lp hf ha hu)).norm.const_mul C
  have ht := (small_condition b hr hs).and hc'
  let K := fun (ε : ℝ) (X : Torus b.N) ↦
    conj (G X) * (U ε X * potentialAct b (centeredCore b.side ε) A X)
  have hm : ∀ᶠ ε in 𝓝[>] (0:ℝ), AEStronglyMeasurable (K ε) volume :=
    ht.mono fun _ h ↦ ((conjugate_lp hg).integrable_mul (h.2.1.lp
      (potential_act_lp hf ha (centeredCore_L2 b.side_pos h.1.1 h.1.2.2)))).aestronglyMeasurable
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᵐ X, ‖K ε X‖ ≤ C * ‖conj (G X)*potentialAct b V A X‖ := by
    refine ht.mono fun ε h ↦ ae_of_all _ fun X ↦ ?_
    simp only [K,potentialAct,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h.2.2 X) (mul_le_mul_of_nonneg_right
      ((potential_dom b (centered_dom b.side_pos h.1.1 h.1.2.1 hs) X).trans (le_abs_self _))
      (norm_nonneg _)) (by positivity) hc) (norm_nonneg _)
  have hp (X : Torus b.N) : Tendsto (fun ε ↦ K ε X) (𝓝[>] 0) (𝓝 0) := by
    have ht' := (((potential_vanish b X).ofReal.mul_const (A X)).norm.const_mul C).const_mul
      ‖conj (G X)‖
    simp only [Complex.ofReal_zero,zero_mul,norm_zero,mul_zero] at ht'
    refine squeeze_zero_norm' ?_ ht'
    exact hc'.mono fun ε h ↦ by
      simp only [K,potentialAct,norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.2 X)
        (by positivity)) (norm_nonneg _)
  have hh := tendsto_integral_filter_of_dominated_convergence _ hm hb hi (ae_of_all _ hp)
  rw [integral_zero] at hh
  exact hh

theorem tiny_left (hf : Regular b.side f) (ha : RealWave A f) (hg : MemLp G 2 volume)
    (hw : UniformWeight U) :
    Tendsto (fun ε ↦ testPair (U ε) (tinyPotential b ε * A) G) (𝓝[>] 0) (𝓝 0) := by
  have ht := (tiny_right hf ha hg hw.star).star
  change Tendsto (fun ε ↦ conj (testPair (fun X ↦ conj (U ε X)) G (tinyPotential b ε * A)))
    (𝓝[>] 0) (𝓝 (conj (0:ℂ))) at ht
  simpa only [testPair_adj,map_zero] using ht

end CoulombBEC
