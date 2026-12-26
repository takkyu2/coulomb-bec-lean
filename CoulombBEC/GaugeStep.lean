module

public import CoulombBEC.RadialForm

/-!
# The two-component comparison in a single labelled coordinate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ t C : ℝ} {F G U : FieldFn N} {f g v w : Amp N}

def twistedCost (ℓ : ℝ) (i : Axis N) (F G V W : FieldFn N) (C t : ℝ) :=
  (1+t) * (normSq (covDiff ℓ t i F V) / t^2 + normSq (covDiff ℓ t i G W) / t^2) +
    (t^2+t) * C^4 * (normSq F + normSq G)

theorem radial_step_int (hF : MemLp F 2 volume) (hG : MemLp G 2 volume)
    (hV : MemLp (fun X ↦ conj (U X) * G X) 2 volume)
    (hW : MemLp (fun X ↦ U X * F X) 2 volume)
    (hC : ∀ X, ‖U X‖ ≤ C) (ℓ : ℝ) (i : Axis N) (ht : 0 < t) :
    normSq (fun X ↦ radialField F G (X + displacement ℓ t i) - radialField F G X) / t^2 ≤
      twistedCost ℓ i F G (fun X ↦ conj (U X) * G X) (fun X ↦ U X * F X) C t := by
  have hv := normSq_int (covDiff_lp hF hV ℓ t i)
  have hw := normSq_int (covDiff_lp hG hW ℓ t i)
  have hr := radial_lp hF hG
  have ha := normSq_int ((translate_norm hr (displacement ℓ t i)).sub hr)
  have hh := integral_mono ha (((hv.add hw).const_mul (1+t)).add
    (((normSq_int hF).add (normSq_int hG)).const_mul ((t^4+t^3)*C^4)))
    (fun X ↦ (radial_norm_diff F G (X+displacement ℓ t i) X).trans_le
      (radial_step ht (hC X) (F X) (G X) (F (X+displacement ℓ t i)) (G (X+displacement ℓ t i))))
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  erw [integral_add ((hv.add hw).const_mul _) (((normSq_int hF).add (normSq_int hG)).const_mul _),
    integral_const_mul,integral_const_mul,integral_add hv hw,
    integral_add (normSq_int hF) (normSq_int hG)] at hh
  rw [div_le_iff₀ (sq_pos_of_pos ht)]
  refine hh.trans_eq ?_
  unfold twistedCost normSq
  field_simp

theorem twisted_limit {V W : FieldFn N} (hf : Domain ℓ f) (hg : Domain ℓ g)
    (hv : Square v) (hw : Square w) (hF : RealWave F f) (hG : RealWave G g)
    (hV : RealWave V v) (hW : RealWave W w) (i : Axis N) (C : ℝ) :
    Tendsto (twistedCost ℓ i F G V W C) (𝓝[>] 0) (𝓝
      (mass (momentum ℓ i f - v) + mass (momentum ℓ i g - w))) := by
  have ht : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ((ht.const_add 1).mul ((covDiff_limit hF hV hf hv i).add
    (covDiff_limit hG hW hg hw i))).add ((((ht.pow 2).add ht).mul_const
      (C^4)).mul_const (normSq F + normSq G))
  unfold twistedCost
  simpa only [show (0:ℝ)^2 = 0 by norm_num,add_zero,zero_mul,one_mul] using hu

end CoulombBEC
