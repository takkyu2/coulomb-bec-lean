module

public import CoulombBEC.WidthContinuity

/-!
# Uniform selection in a compact band, down to and including zero energy
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε P M τ t d : ℝ}
variable {ψ : Amp b.N} {S : Set (Amp b.N)}

theorem choose_width_radius (hε : 0 < ε) (M : ℝ) :
    ∃ τ R : ℝ, 0 < τ ∧ 0 < R ∧ R < 1/8 ∧ R*(1+M) ≤ 1 ∧
      ∀ t ∈ Set.Icc 0 M, widthError 0 R 0 M τ t < ε := by
  let τ := ε/(2*(1+M^2))
  have ht : 0 < τ := by unfold τ; positivity
  have hu : ∀ᶠ R : ℝ in 𝓝 0, ∀ t ∈ Set.Icc 0 M, widthError 0 R 0 M τ t < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t htt
    apply (radius_cont M τ).continuousAt.eventually_lt continuousAt_const
    rw [width_corner]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ htt.1 htt.2 2)) ht.le).trans_lt ?_
    unfold τ
    field_simp
    norm_num
  have hh : ∀ᶠ R : ℝ in 𝓝 0, R*(1+M) < 1 :=
    (continuousAt_id.mul continuousAt_const).eventually_lt continuousAt_const
      (by simp : (0:ℝ) * (1+M) < 1)
  obtain ⟨x,⟨hh',hs,hu'⟩,hx⟩ :=
    ((tendsto_inv_atTop_zero.eventually (hh.and ((gt_mem_nhds (by norm_num :
      (0:ℝ)<1/8) : ∀ᶠ R : ℝ in 𝓝 0, R < 1/8).and hu))).and (eventually_gt_atTop 0)).exists
  exact ⟨τ,x⁻¹,ht,inv_pos.mpr hx,hs,hh'.le,hu'⟩

theorem choose_width_scales (h₀ : ∀ t ∈ Set.Icc 0 M, widthError 0 R 0 M τ t < ε) :
    ∃ P : ℝ, 1 ≤ P ∧ M ≤ P^2 ∧ ∀ᶠ d in atTop, P^11 ≤ d ∧
      ∀ t ∈ Set.Icc 0 M, widthError d R P M τ t < ε := by
  have hu : ∀ᶠ w : ℝ × ℝ in 𝓝 (0,0), ∀ t ∈ Set.Icc 0 M,
      widthError w.2⁻¹ R w.1⁻¹ M τ t < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro t ht
    apply (width_cont R M τ).continuousAt.eventually_lt continuousAt_const
    simpa only [inv_zero] using h₀ t ht
  rw [nhds_prod_eq] at hu
  obtain ⟨P,hP,hP',hv⟩ := ((eventually_ge_atTop (1:ℝ)).and ((eventually_ge_atTop M).and
    (tendsto_inv_atTop_zero.eventually hu.curry))).exists
  refine ⟨P,hP,hP'.trans (by nlinarith),?_⟩
  filter_upwards [eventually_ge_atTop (P^11),tendsto_inv_atTop_zero.eventually hv] with d hd h
  exact ⟨hd,by simpa only [inv_inv] using h⟩

end CoulombBEC
