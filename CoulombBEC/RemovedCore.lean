module

public import CoulombBEC.FieldCap

/-!
# Taking the singular limit in the dual pairing and the square norm
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {R C D : ℝ} {p : Wave} {F : FieldFn b.N}
    {U V W : ℝ → VectorWave b.N}

def StableBand (b : Box) (R : ℝ) (p : Wave) (U : ℝ → VectorWave b.N) :=
  ∀ X : Torus b.N, ∀ ε δ, SmallBand b.side R ε p → SmallBand b.side R δ p →
    Clearance b.side ε X → Clearance b.side δ X → ∀ a, U ε a X = U δ a X

theorem integrable_sqrt_abs {G : Torus b.N → ℝ} (h : Integrable G) :
    MemLp (fun X ↦ Real.sqrt |G X|) 2 volume := by
  have hm := Real.continuous_sqrt.comp_aestronglyMeasurable h.abs.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  simpa only [Function.comp_apply,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (abs_nonneg _)] using h.abs

theorem FieldCap.realize (hu : FieldCap b R p F U C) (hs : ShortMode b.side R p)
    (hm : ∀ ε, SmallBand b.side R ε p → FiniteField (U ε)) (hst : StableBand b R p U) :
    ∃ Y : VectorWave b.N, FiniteField Y ∧ fieldMass Y ≤ C ∧
      ∀ a, Tame b.side F (fun ε ↦ U ε a) (Y a) := by
  classical
  obtain ⟨G,T,hg,ht,hb⟩ := hu
  let V (ε : ℝ) := if SmallBand b.side R ε p then U ε else 0
  let Y : VectorWave b.N := fun a X ↦ limUnder (𝓝[>] (0:ℝ)) (fun ε ↦ U ε a X)
  have hv (ε : ℝ) (a : Axis b.N) : AEStronglyMeasurable (V ε a) volume := by
    unfold V
    split
    · exact (hm ε ‹_› a).aestronglyMeasurable
    exact aestronglyMeasurable_zero
  have he : ∀ᵐ X, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a, U ε a X = Y a X := by
    filter_upwards [clearance_ae b.side_pos] with X hx
    have hh := hs.eventually.and hx.eventually
    refine hh.mono fun ε hε a ↦ ?_
    have ht : (fun δ ↦ U δ a X) =ᶠ[𝓝[>] (0:ℝ)] fun _ ↦ U ε a X :=
      hh.mono fun δ hδ ↦ hst X δ ε hδ.1 hε.1 hδ.2 hε.2 a
    exact ht.tendsto.limUnder_eq.symm
  have hy (a) : AEStronglyMeasurable (Y a) volume := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) (fun ε ↦ hv ε a) ?_
    filter_upwards [he] with X hx
    refine EventuallyEq.tendsto ?_
    filter_upwards [hx,hs.eventually] with ε hε h
    simp [V,h,hε]
  have hk : IntBudget volume (vectorPower Y) C := by
    refine hg.mono_ae (Finset.aestronglyMeasurable_fun_sum _ (fun a _ ↦ (hy a).norm.pow 2)) ?_
    filter_upwards [he,hb,clearance_ae b.side_pos] with X hx hX hz
    obtain ⟨ε,hε,hδ,hh⟩ := (hx.and (hs.eventually.and hz.eventually)).exists
    refine ⟨vectorPower_nn _ _,?_⟩
    simpa only [vectorPower,hε] using (hX ε hδ).1 hh
  have hf : FiniteField Y := by
    intro a
    apply (memLp_two_iff_integrable_sq_norm (hy a)).mpr
    exact hk.1.mono_nonneg ((hy a).norm.pow 2) (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun X ↦ component_power Y X a)
  refine ⟨Y,hf,?_,fun a ↦ ⟨hs.eventually.mono (fun ε hε ↦
      (hm ε hε a).aestronglyMeasurable),?_,?_⟩⟩
  · unfold fieldMass normSq
    rw [← integral_finsetSum _ (fun a _ ↦ normSq_int (hf a))]
    exact hk.2
  · exact he.mono fun X hx ↦ EventuallyEq.tendsto (hx.mono fun _ h ↦ h a)
  refine ⟨Real.sqrt T,_,integrable_sqrt_abs hg.1,hs.eventually.mono fun ε hε ↦ ?_⟩
  filter_upwards [hb] with X hx
  have hn := zero_le_one.trans (collisionWeight_ge b.side X)
  have hw := (component_power (U ε) X a).trans (hx ε hε).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,mul_pow,Real.sq_sqrt ht,Real.sq_sqrt (abs_nonneg _)]
  exact hw.trans (by linarith only [le_abs_self (G X),show 0 ≤
    2 * (Real.sqrt T * (collisionWeight b.side X * ‖F X‖)) * Real.sqrt |G X| by positivity])

end CoulombBEC
