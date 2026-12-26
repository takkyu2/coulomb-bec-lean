module

public import CoulombBEC.FieldAmplitude
public import CoulombBEC.CloudResidue

/-!
# Actual point charges in the near part of the local field
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant

variable {b : Box} {ℓ T : ℝ}

def nearbySources (b : Box) (T : ℝ) (z : Site) (X : Torus b.N) :=
  univ.filter fun i ↦ siteRadius b.side (site X i-z) ≤ T+2

def nearPotential (b : Box) (X : Torus b.N) (x : Site) :=
  (∑ i, shortCharge b.side (site X i-x)) / b.density

def regionBall (ℓ T : ℝ) (z : Site) := {x : Site | siteRadius ℓ (x-z) ≤ T}

theorem regionBall_meas (ℓ T : ℝ) (z : Site) : MeasurableSet (regionBall ℓ T z) :=
  measurableSet_le ((siteRadius_cont ℓ).comp
    (continuous_id.sub continuous_const)).measurable measurable_const

theorem site_reverse (x : Site) : MeasurePreserving (fun y ↦ x-y) volume volume := by
  simp only [sub_eq_add_neg]
  exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)

theorem nearbySources_count (ht : 1 ≤ T) (z : Site) (X : Torus b.N) :
    (↑(nearbySources b T z X).card:ℝ) / b.density ≤ (T+3)^4 * localDensity b z X := by
  rw [localDensity,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ b.density_pos.le
  rw [mul_sum]
  have h₀ : (↑(nearbySources b T z X).card:ℝ) = ∑ _i ∈ nearbySources b T z X, (1:ℝ) := by simp
  rw [h₀,nearbySources,sum_filter]
  refine sum_le_sum fun i _ ↦ ?_
  have hn := radius_nn b.side_pos (site X i-z)
  split
  next hh =>
    rw [halfTail,← mul_div_assoc,le_div_iff₀ (by positivity)]
    have hp : 1 + siteRadius b.side (site X i-z) ≤ T+3 := by linarith only [hh]
    have hs : Real.sqrt (1 + siteRadius b.side (site X i-z)) ≤ T+3 := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> nlinarith only [ht,hp]
    rw [one_mul,mul_one,pow_succ _ 3]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp _) hs (by positivity) (by positivity)
  exact mul_nonneg (by positivity) (halfTail_pos _ hn).le

theorem nearPotential_sum (z : Site) (X : Torus b.N) {x : Site}
    (hx : x ∈ regionBall b.side T z) :
    nearPotential b X x =
      (∑ i ∈ nearbySources b T z X, shortCharge b.side (site X i-x)) / b.density := by
  rw [nearPotential,nearbySources]
  refine congrArg (· / b.density) (sum_subset (filter_subset _ _) ?_).symm
  intro i hi hh
  have he := siteRadius_sub b.side_pos (site X i) z x
  rw [radius_flip _ z x] at he
  change siteRadius b.side (x-z) ≤ T at hx
  exact shortCharge_far b.side_pos (le_of_not_gt fun hv ↦ hh
    (mem_filter.mpr ⟨hi,by linarith only [hx,he,hv]⟩))

theorem nearby_bound (hl : 1 < b.side/2) (z : Site) (X : Torus b.N) :
    b.volume * (∫ x in regionBall b.side T z, nearPotential b X x ^2) ≤
      ((↑(nearbySources b T z X).card:ℝ) / b.density)^2 * singularCost := by
  let t := nearbySources b T z X
  let P := fun i (x : Site) ↦ shortCharge b.side (site X i-x)^2
  let c := (t.card:ℝ) / b.density^2
  have hc : 0 ≤ c := by unfold c; positivity
  have hi (i) (_ : i ∈ t) : Integrable (P i) volume :=
    (site_reverse (site X i)).integrable_comp_of_integrable (shortCharge_int hl)
  have hu := (integrable_finsetSum t hi).const_mul c
  have hs : (∫ x in regionBall b.side T z, nearPotential b X x ^2) ≤
      ∫ x, c * ∑ i ∈ t, P i x := by
    refine le_trans ?_ (setIntegral_le_integral (s:=regionBall b.side T z) hu
      (ae_of_all _ fun _ ↦ mul_nonneg hc (sum_nonneg fun _ _ ↦ sq_nonneg _)))
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hu.integrableOn
      ((ae_restrict_mem (regionBall_meas _ _ _)).mono fun x hx ↦ ?_)
    change nearPotential b X x^2 ≤ c * ∑ i ∈ t, P i x
    rw [nearPotential_sum z X hx,div_pow]
    have he := sum_mul_sq_le_sq_mul_sq t (fun _ ↦ (1:ℝ))
      (fun i ↦ shortCharge b.side (site X i-x))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
    exact (div_le_div_of_nonneg_right he (sq_nonneg b.density)).trans_eq
      (div_mul_eq_mul_div _ _ _).symm
  refine (mul_le_mul_of_nonneg_left hs b.vol_pos.le).trans ?_
  have hp (i) : (∫ x, P i x) = ∫ x, shortCharge b.side x ^2 :=
    integral_sub_left_eq_self (fun x ↦ shortCharge b.side x ^2) volume (site X i)
  rw [integral_const_mul,integral_finsetSum t hi]
  simp only [hp,sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (shortCharge_norm hl) (sq_nonneg _))
  rw [Box.volume]
  unfold c t
  exact le_of_eq (by ring)

end CoulombBEC
