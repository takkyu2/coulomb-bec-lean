module

public import CoulombBEC.GroundMotion
public import CoulombBEC.EventualUpper

/-!
# Uniform choice of the velocity cutoff and the tail parameter
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {f : (i : ι) → Amp (B i).N}
    {G : (i : ι) → FieldFn (B i).N} {W δ : ℝ}

theorem tail_limit (h : ∀ i, Ground (B i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (P R : ℝ) :
    Tendsto (fun i ↦ tailRate P R (B i).density (chargeError (B i) (f i))) l
      (𝓝 (tailRate P R 0 0)) := by
  have hA := charge_error_tendsto h hl hd
  have hs := ((hA.add (((tendsto_const_nhds (x := 3*staticConstant)).div_atTop hd).const_mul
    (modeBudget P))).const_mul ((1+P^2)^2)).const_mul (8*R)
  simpa only [tailRate,diffLoad,div_zero] using
    ((((tendsto_const_nhds (x := taggedCost P)).div_atTop hd).add_const
      (9 * fieldDirichlet P / (2*R))).add hs)

theorem local_motion (h : ∀ i, Ground (B i) (f i)) (hw : ∀ i, RealWave (G i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, Infinitesimal (B i) (G i) δ C := by
  have he : Tendsto (fun P : ℝ ↦ (shellConstant+5/2) / P^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  obtain ⟨P,hP,hg⟩ := ((eventually_ge_atTop 1).and (he.eventually
    (gt_mem_nhds (show 0 < (δ/2)^2 by positivity)))).exists
  have hp := zero_lt_one.trans_le hP
  have ht : Tendsto (fun R ↦ tailRate P R 0 0) atTop (𝓝 0) := by
    simp only [tailRate,diffLoad,div_zero,mul_zero,add_zero,zero_add]
    exact tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  obtain ⟨R,hR,hc⟩ := ((eventually_gt_atTop 0).and (ht.eventually
    (gt_mem_nhds (show 0 < (δ/2)^2*δ^2 by positivity)))).exists
  refine ⟨4*diagonalBound P,?_,?_⟩
  · have := modeBudget_pos hp
    have := shellConstant_pos
    unfold diagonalBound
    positivity
  filter_upwards [hl,hd.eventually (eventually_ge_atTop (driftScale P^4)),
    (tail_limit h hl hd P R).eventually_le_const hc] with i hi hj hk
  exact ground_motion (h i) (hw i) hi hP hj hR hδ hu hg hk

end Walk

end CoulombBEC
