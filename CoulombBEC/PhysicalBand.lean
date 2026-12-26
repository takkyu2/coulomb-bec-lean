module

public import CoulombBEC.PhysicalProfiles

/-!
# Smooth support of the annular Coulomb coefficient across the periodic seam
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ s R ε r : ℝ} {i j : Fin N} {X : Torus N}

structure CutBand (ℓ R ε : ℝ) : Prop where
  small : 0 < ε
  ordered : ε ≤ R
  inside : R ≤ ℓ/8

def bandMask (ℓ R ε : ℝ) (i j : Fin N) :=
  scaledShape ℓ R i j bumpShape + (-1:ℝ) • scaledShape ℓ ε i j bumpShape

def bandGreen (ℓ R ε : ℝ) (i j : Fin N) (X : Torus N) :=
  (cutProfile R (sep ℓ i j X) - cutProfile ε (sep ℓ i j X)) / sep ℓ i j X

theorem BoxSmooth.localize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Torus N → E} (h : ∀ X, ∃ V, BoxSmooth ℓ V ∧ U =ᶠ[𝓝 X] V) :
    BoxSmooth ℓ U := by
  rw [BoxSmooth,contDiff_iff_contDiffAt]
  intro x
  obtain ⟨V,hv,he⟩ := h (wrap ℓ x)
  exact (show ContDiff ℝ ∞ (V ∘ wrap ℓ) from hv).contDiffAt.congr_of_eventuallyEq
    (he.comp_tendsto (wrap_cont ℓ).continuousAt)

namespace CutBand

variable (h : CutBand ℓ R ε)
include h

theorem pos : 0 < R := h.small.trans_le h.ordered
theorem side : 0 < ℓ := by linarith [h.pos,h.inside]
theorem outer : R < ℓ/2 := by linarith [h.side,h.inside]

theorem smooth_mask (i j : Fin N) : BoxSmooth ℓ (bandMask ℓ R ε i j) :=
  (bump_local.scaled h.side h.pos h.outer i j).add
    ((bump_local.scaled h.side h.small (h.ordered.trans_lt h.outer) i j).scale _)

theorem band_value (i j : Fin N) (X : Torus N) :
    bandGreen ℓ R ε i j X = bandMask ℓ R ε i j X / sep ℓ i j X := by
  rw [bandGreen,bandMask,Pi.add_apply,Pi.smul_apply,smul_eq_mul,bump_value h.side h.pos,
    bump_value h.side h.small,sub_eq_add_neg,neg_one_mul]

theorem band_off (hx : sep ℓ i j X ∉ Set.Icc (ε/2) R) :
    bandGreen ℓ R ε i j =ᶠ[𝓝 X] 0 := by
  have hc : Continuous (sep ℓ i j) := pair_radius_cont _ _ _
  filter_upwards [hc.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)] with Y hy
  have hn := sep_nn h.side i j Y
  rcases lt_or_ge (sep ℓ i j Y) (ε/2) with ht|ht
  · rw [bandGreen,cut_one h.pos hn (by linarith [h.ordered]),cut_one h.small hn ht.le,
      sub_self,zero_div,Pi.zero_apply]
  have hr : R < sep ℓ i j Y := lt_of_not_ge (fun he ↦ hy ⟨ht,he⟩)
  rw [bandGreen,cut_zero h.pos hr.le,cut_zero h.small (h.ordered.trans hr.le),
    sub_self,zero_div,Pi.zero_apply]

theorem band_patch (hx : sep ℓ i j X ∈ Set.Icc (ε/2) R) (hr : r = sep ℓ i j X) :
    bandGreen ℓ R ε i j =ᶠ[𝓝 X]
      (3*r)⁻¹ • (bandMask ℓ R ε i j * scaledShape ℓ (3*r) i j ringShape) := by
  have hc : Continuous (sep ℓ i j) := pair_radius_cont _ _ _
  have hp : 0 < r := by linarith [hx.1,h.small]
  have h₁ : 3*r/8 < sep ℓ i j X := by linarith
  have h₂ : sep ℓ i j X < 3*r/2 := by linarith
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₁),
    hc.continuousAt.eventually (gt_mem_nhds h₂)] with Y hy hz
  change 3*r/8 < sep ℓ i j Y at hy
  change sep ℓ i j Y < 3*r/2 at hz
  have he : 0 < 3*r := by positivity
  have hu := scaled_norm h.side he i j Y
  rw [← sep] at hu
  rw [h.band_value,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,scaledShape,
    ring_exact (by rw [hu,le_div_iff₀ he]; linarith) (by rw [hu,div_le_iff₀ he]; linarith),hu]
  have hn : 0 < sep ℓ i j Y := by linarith
  field_simp

theorem smooth (i j : Fin N) : BoxSmooth ℓ (bandGreen ℓ R ε i j) := by
  apply BoxSmooth.localize
  intro X
  by_cases hx : sep ℓ i j X ∈ Set.Icc (ε/2) R
  · have he : 0 < 3 * sep ℓ i j X := by linarith [h.small,hx.1]
    have hu : 3 * sep ℓ i j X < ℓ/2 := by linarith [hx.2,h.inside,h.side]
    exact ⟨_,((h.smooth_mask i j).mul (ring_local.scaled h.side he hu i j)).scale _,
      h.band_patch hx rfl⟩
  exact ⟨0,BoxSmooth.const ℓ 0,h.band_off hx⟩

end CutBand

end CoulombBEC
