module

public import CoulombBEC.SignalStep
public import CoulombBEC.SurveyTail

/-!
# Simultaneous variations bounded by an inverse cube sum around the moving particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

theorem radius_axis_small {ℓ t : ℝ} (hl : 0 < ℓ) (ht : |t| < ℓ/2) (c : Three) :
    siteRadius ℓ (axisShift ℓ t c) = |t| := by
  have he : ‖t • axisUnit c‖ = |t| := by simp [axisUnit,norm_smul]
  have hx : shiftBy ℓ (t • axisUnit c) = axisShift ℓ t c := by
    have h₀ : shiftBy ℓ (0:Space) = 0 := by ext; simp [shiftBy]
    simpa only [zero_add,h₀] using shift_axis ℓ 0 c t
  rw [← hx,← lift_norm hl,shift_lift_small hl (he.trans_lt ht)]
  exact he

omit [Fintype Q] in
theorem meter_step (a : J → Site) (e : Q → J → ℝ) (q : Q) (X : Torus b.N)
    (i : Fin b.N) (y : Site) :
    cloudMeter b a e q (X+place i y) - cloudMeter b a e q X =
      (cloudSignal b.side a e false q (site X i+y) -
        cloudSignal b.side a e false q (site X i))/b.density := by
  rw [cloudMeter,cloudMeter,← sub_div,← sum_sub_distrib,
    sum_eq_single_of_mem i (mem_univ _)]
  · rw [site_add,site_place]
  intro j _ hj
  rw [site_add,site_place_ne _ hj,add_zero,sub_self]

omit [Fintype Q] in
theorem CloudDipoles.meter_d (h : CloudDipoles b z a μ e) (hl : 1 < b.side/2)
    (q : Q) (X : Torus b.N) (α : Axis b.N) :
    |axisD b.side α (cloudMeter b a e q) X| ≤ mixedPrice *
      cubeTail (siteRadius b.side (site X α.1-z q)) / b.density := by
  obtain ⟨i,c⟩ := α
  have hh := ((cloudMeter_smooth hl a e q).slope b.side_pos (i,c) X).tendsto_slope_zero_right
  refine le_of_tendsto hh.abs ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with t ht hu
  change 0 < t at ht
  change t < 1 at hu
  simp only [zero_add,disp_zero,add_zero,smul_eq_mul,inv_mul_eq_div]
  simp only [← place_axis,meter_step,abs_div,abs_of_pos ht,abs_of_pos b.density_pos]
  have he := radius_axis_small b.side_pos (show |t| < b.side/2 by
    rw [abs_of_pos ht]; exact hu.trans hl) c
  rw [abs_of_pos ht] at he
  have hx := h.signal_step hl false q (site X i) (axisShift b.side t c) (he.trans_le hu.le)
  rw [he] at hx
  rw [div_le_iff₀ ht,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hx b.density_pos.le

def cubePile (ℓ : ℝ) (z : Q → Site) (x : Site) :=
  ∑ q, cubeTail (siteRadius ℓ (x-z q))

theorem cubePile_nn {ℓ : ℝ} (hl : 0 < ℓ) (z : Q → Site) (x : Site) :
    0 ≤ cubePile ℓ z x := sum_nonneg fun _ _ ↦ (cubeTail_pos (radius_nn hl _)).le

theorem CloudDipoles.pile (h : CloudDipoles b z a μ e) (hl : 1 < b.side/2) (X : Torus b.N) :
    b.density ^ 2 * jointDir b.side (cloudMeter b a e) X ≤
      3 * mixedPrice^2 * ∑ i, cubePile b.side z (site X i)^2 := by
  unfold jointDir
  rw [Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_sum]
  have he (c : Three) := sum_le_sum (s:=univ) fun q _ ↦ h.meter_d hl q X (i,c)
  have hb (c : Three) : b.density^2 * (∑ q, |axisD b.side (i,c) (cloudMeter b a e q) X|)^2 ≤
      mixedPrice^2 * cubePile b.side z (site X i)^2 := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun _ _ ↦ abs_nonneg _) (he c) 2) (sq_nonneg _)).trans_eq ?_
    rw [← sum_div,← mul_sum,cubePile]
    have := b.density_pos
    field_simp
  exact (sum_le_sum fun c _ ↦ hb c).trans_eq (by simp [Three]; ring)

end CoulombBEC
