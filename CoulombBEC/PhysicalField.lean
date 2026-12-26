module

public import CoulombBEC.NearbySources

/-!
# The point field measured relative to an explicit local reference
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {T M : ℝ} {t : Finset Space}

def physicalField (b : Box) (X : Torus b.N) (x : Site) :=
  (∑ i, greenKernel b.side 1 (site X i-x)) / b.density

def zeroReference (b : Box) (z : Site) (X : Torus b.N) :=
  smoothPotential b X z - (b.N:ℝ) * fullOffset b / b.density

def fieldOscillation (b : Box) (T : ℝ) (z : Site) (X : Torus b.N) :=
  b.volume * ∫ x in regionBall b.side T z, (physicalField b X x - zeroReference b z X)^2

theorem physicalField_eq (hl : 1 < b.side/2) (z : Site) (X : Torus b.N) :
    ∀ᵐ x, physicalField b X x - zeroReference b z X =
      (smoothPotential b X x - smoothPotential b X z) + nearPotential b X x := by
  have he (i : Fin b.N) := (site_reverse (site X i)).quasiMeasurePreserving.ae
    (point_decomposition hl)
  filter_upwards [ae_all_iff.mpr he] with x hx
  simp only [physicalField,zeroReference,nearPotential,smoothPotential,hx,
    sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem potential_lp {U : Site → ℝ} (hu : MemLp U 2 volume) (X : Torus b.N) :
    MemLp (fun x ↦ (∑ i, U (site X i-x)) / b.density) 2 volume := by
  simp only [div_eq_mul_inv]
  exact (memLp_finsetSum univ (fun i _ ↦ hu.comp_measurePreserving
    (site_reverse (site X i)))).mul_const b.density⁻¹

theorem physicalField_int (hl : 1 < b.side/2) (X : Torus b.N) (c : ℝ) :
    Integrable (fun x ↦ (physicalField b X x-c)^2) volume := by
  have hp := (potential_lp (green_kernel zero_lt_one hl).real_lp X).sub
    (memLp_const (μ:=volume) c)
  simpa only [physicalField,Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp

theorem nearPotential_int (hl : 1 < b.side/2) (X : Torus b.N) :
    Integrable (fun x ↦ nearPotential b X x^2) volume := by
  have hp := potential_lp (shortCharge_lp hl) X
  simpa only [nearPotential,Real.norm_eq_abs,sq_abs] using
    (memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable).mp hp

theorem region_mass (b : Box) (ht : 0 < T) (z : Site) :
    b.volume * (∫ _x in regionBall b.side T z, (1:ℝ)) ≤ volumeShell * T^3 := by
  have he : (regionBall b.side T z).indicator (fun _ ↦ (1:ℝ)) =
      fun x ↦ reached b.side T (x-z) := by
    funext x
    by_cases hx : siteRadius b.side (x-z) ≤ T <;> simp [Set.indicator,regionBall,reached,hx]
  rw [← integral_indicator (regionBall_meas _ _ _),he,integral_sub_right_eq_self]
  exact reached_volume b.side_pos ht

theorem fieldOscillation_le (ht : 1 ≤ T) (hl : 1 < b.side/2)
    (z : Site) (X : Torus b.N)
    (hh : ∀ x ∈ regionBall b.side T z, |smoothPotential b X x - smoothPotential b X z| ≤ M) :
    fieldOscillation b T z X ≤
      2*M^2 * (volumeShell*T^3) +
      2 * (((↑(nearbySources b T z X).card:ℝ)/b.density)^2 * singularCost) := by
  let V := regionBall b.side T z
  have hi : IntegrableOn (fun _ ↦ (1:ℝ)) V volume := (integrable_const _).integrableOn
  have hj := (nearPotential_int hl X).integrableOn (s:=V)
  have he := (hi.const_mul (2*M^2)).add (hj.const_mul 2)
  have hx : ∀ᵐ x ∂volume.restrict V, (physicalField b X x - zeroReference b z X)^2 ≤
      2*M^2 * 1 + 2*nearPotential b X x^2 := by
    filter_upwards [ae_restrict_mem (regionBall_meas b.side T z),
      ae_restrict_of_ae (physicalField_eq hl z X)] with x hv h
    rw [h]
    have hk := sq_le_sq.mpr ((hh x hv).trans (le_abs_self _))
    nlinarith only [hk,sq_nonneg (smoothPotential b X x - smoothPotential b X z -
      nearPotential b X x)]
  have h₁ := integral_mono_ae (physicalField_int hl X (zeroReference b z X)).integrableOn he hx
  rw [integral_add' (hi.const_mul (2*M^2)) (hj.const_mul 2),
    integral_const_mul,integral_const_mul] at h₁
  refine (mul_le_mul_of_nonneg_left h₁ b.vol_pos.le).trans ?_
  rw [mul_add,mul_left_comm b.volume,mul_left_comm b.volume 2]
  exact add_le_add (mul_le_mul_of_nonneg_left (region_mass b (zero_lt_one.trans_le ht) z)
    (by positivity)) (mul_le_mul_of_nonneg_left (nearby_bound hl z X) zero_le_two)

def variationPrice (T : ℝ) :=
  2*(netFactor T*(1+signalCost T))^2 * (volumeShell*T^3) +
    2*((T+3)^4)^2 * singularCost

theorem variationPrice_pos (ht : 1 ≤ T) : 0 < variationPrice T := by
  have := zero_lt_one.trans_le ht
  have := netFactor_pos T
  have := signalCost_nn ht
  have := volumeShell_pos
  have := singularCost_nn
  unfold variationPrice
  positivity

theorem field_bound (ht : 1 ≤ T) (hl : 3*T < b.side/2) (hn : ProbeNet t)
    (z : Site) (X : Torus b.N) (ha : localDensity b z X ≤ M)
    (hh : ∀ v ∈ t, |fieldIncrement b z v X| ≤ M) :
    fieldOscillation b T z X ≤ variationPrice T * M^2 := by
  have hm := (localDensity_nn z X).trans ha
  have hv (x) (hx : x ∈ regionBall b.side T z) :
      |smoothPotential b X x - smoothPotential b X z| ≤
        netFactor T*(M + signalCost T*M) :=
    (localOffset_bound ht hl hn z X hm hh x hx).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ha (signalCost_nn ht))) (netFactor_pos T).le)
  have hy := (nearbySources_count ht z X).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  refine (fieldOscillation_le ht (by linarith) z X hv).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) b.density_pos.le) hy 2)
        singularCost_nn) zero_le_two)).trans_eq ?_)
  unfold variationPrice
  ring

end CoulombBEC
