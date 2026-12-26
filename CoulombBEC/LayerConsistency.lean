module

public import CoulombBEC.HeatDifference
public import CoulombBEC.PotentialDifference
public import CoulombBEC.WaveSize

/-!
# Strong cancellation of the first-order splitting error on point-charge eigenstates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {E s ε : ℝ} {f : Amp b.N} {F G L : FieldFn b.N} {H : ℝ → FieldFn b.N}

def layerResidue (b : Box) (E : ℝ) (F : FieldFn b.N) (H : ℝ → FieldFn b.N) (t : ℝ) :
    FieldFn b.N :=
  ((shortTime t:ℂ))⁻¹ • (pointLayer b E (shortTime t) (H t) - F)

theorem layerResidue_eq (b : Box) (E : ℝ) (F : FieldFn b.N) (H : ℝ → FieldFn b.N) (t : ℝ) :
    layerResidue b E F H t = gainQuot (fun X ↦ E-pointEnergy b X) F t -
      timeFactor (fun X ↦ E-pointEnergy b X) t * heatQuot F H t := by
  funext X
  simp only [layerResidue,pointLayer,weightedWave,expWeight,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,Pi.mul_apply,timeFactor,heatQuot,gainQuot,complexifyField,Function.comp_apply,
    expSlope,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem Eigen.layer_consistency (h : Eigen b E f) (hf : RealWave F f)
    (hl : 1 < b.side/2) (hk : ∀ t, HeatPair b.side (shortTime t) F (H t)) :
    Strong (layerResidue b E F H) 0 := by
  obtain ⟨L,hh⟩ := h.regular.lap.represent
  obtain ⟨C,hC⟩ := green_floor b
  let U := fun X ↦ E-pointEnergy b X
  have hu : AEStronglyMeasurable U volume :=
    aestronglyMeasurable_const.sub (point_int hl).aestronglyMeasurable
  have hb (X) : U X ≤ E-C := sub_le_sub_left (hC X) E
  have he : ∀ᵐ X, (U X:ℂ)*F X = L X := by
    filter_upwards [h.point_equation zero_lt_one hl hf hh] with X hx
    rw [show U X = E - pairPotential b (greenKernel b.side 1) X from rfl,
      Complex.ofReal_sub,sub_mul,← hx,add_sub_cancel_right]
  have hd := (gainQuot_strong hu hb hf.lp hh.lp he).sub
    ((heatQuot_strong hk hf hh).timeFactor_mul hu hb)
  exact hd.congr (fun t ↦ by rw [layerResidue_eq]; exact ae_eq_refl _)
    (ae_of_all _ fun X ↦ sub_self _)

theorem HeatPair.unique {ℓ : ℝ} {N : ℕ} {X Y Z : FieldFn N}
    (h : HeatPair ℓ s X Y) (g : HeatPair ℓ s X Z) : Y =ᵐ[volume] Z :=
  fc_unique h.finish g.finish (funext fun k ↦ (h.modes k).trans (g.modes k).symm)

theorem Eigen.layer_error (h : Eigen b E f) (hf : RealWave F f)
    (hl : 1 < b.side/2) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ G, PointStep b E s F G → waveSize (G-F) ≤ s*ε := by
  choose H hk using fun t ↦ heat_exists b.side (shortTime_nn t) hf.lp
  have ht := (h.layer_consistency hf hl hk).waveSize_limit
  rw [waveSize_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he),shortTime_eq,self_mem_nhdsWithin] with t ht hs hp
  rintro G ⟨Z,hZ,hG⟩
  have hn : 0 < t := hp
  have hy : G-F =ᵐ[volume] pointLayer b E t (H t)-F := by
    have ha := hk t
    rw [hs] at ha
    filter_upwards [hG,hZ.unique ha] with X hx hy
    simp only [Pi.sub_apply,pointLayer,weightedWave,Pi.mul_apply] at hx ⊢
    rw [hx,hy]
  change waveSize (fun X ↦ (shortTime t:ℂ)⁻¹ *
    ((pointLayer b E (shortTime t) (H t) - F) X)) < ε at ht
  rw [hs,waveSize_scale,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
    inv_mul_eq_div,div_lt_iff₀ hn] at ht
  rw [waveSize_congr hy,mul_comm]
  exact ht.le

end CoulombBEC
