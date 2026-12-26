module

public import CoulombBEC.AreaCount

/-!
# Simultaneous field estimates without assuming any analytic bounds on the state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}
    {K B c : ℝ} {g : Site → ℝ} {ψ : Amp b.N} {F : FieldFn b.N}
variable {L : ℝ}

def areaConstant (L : ℝ) :=
  625 + volumeHalf + 32 * L + mixedPrice * (32 * L) + 3*mixedPrice^2 * (32 * L)

theorem area_prices (hl : 1 ≤ L) :
    625 ≤ areaConstant L ∧ volumeHalf ≤ areaConstant L ∧
    32*L ≤ areaConstant L ∧ mixedPrice * (32*L) ≤ areaConstant L ∧
    3*mixedPrice^2 * (32*L) ≤ areaConstant L := by
  have ha := mul_nonneg mixedPrice_pos.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 32)
    (zero_le_one.trans hl))
  have hb := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg mixedPrice))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (zero_le_one.trans hl))
  unfold areaConstant
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [ha,hb,hl,volumeHalf_pos]

theorem AreaCount.census [Nonempty Q] (h : AreaCount b.side L z) :
    Census b.side (areaConstant L) (areaConstant L) (halfPile b.side 3 z) := by
  obtain ⟨h₀,_,h₁,_,_⟩ := area_prices h.scale
  have hp : 1 ≤ areaConstant L := by linarith only [h₀]
  refine ⟨hp,hp,halfPile_pos b.side_pos _ _,fun x ↦ ?_,fun x y hxy ↦ ?_,
    halfPile_cont b.side_pos _ _⟩
  · exact (sum_le_sum fun q _ ↦ halfTail_lower (m:=2)
      (radius_nn b.side_pos (x-z q))).trans ((h.low b.side_pos x).trans h₁)
  exact (halfPile_local b.side_pos z x y hxy).trans
    (mul_le_mul_of_nonneg_right (by linarith only [h₀]) (halfPile_nn b.side_pos _ _ _))

theorem CloudDipoles.survey [Nonempty Q] (h : CloudDipoles b z a μ e)
    (hl : 1 < b.side/2) (ha : AreaCount b.side L z) :
    Survey b z a μ e (halfPile b.side 3 z) (areaConstant L) := by
  obtain ⟨h₀,h₁,_,h₂,h₃⟩ := area_prices ha.scale
  refine ⟨h,ha.census,(halfPile_volume b.side_pos z).trans
    (mul_le_mul_of_nonneg_right h₁ (by positivity)),fun X ↦ ?_,
    cloudMeter_smooth hl _ _,fun X ↦ ?_,?_⟩
  · exact (halfPile_marks z X).trans (mul_le_mul_of_nonneg_right h₀
      (sum_nonneg fun _ _ ↦ halfPile_nn b.side_pos _ _ _))
  · refine (h.pile hl X).trans ?_
    rw [siteTally,mul_sum,mul_sum]
    exact sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (ha.square b.side_pos (site X i))
        (mul_nonneg (by norm_num) (sq_nonneg _))).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₃ (halfPile_nn b.side_pos _ _ _))
  rw [sum_comm,show areaConstant L * (Fintype.card Q:ℝ) = ∑ _q : Q, areaConstant L by
    simp [mul_comm]]
  refine sum_le_sum fun r _ ↦ (sum_le_sum fun q _ ↦ h.coupling hl q r).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ha.cube b.side_pos (z r)) mixedPrice_pos.le).trans h₂

theorem Ground.area_field_tail [Nonempty Q] (h : Ground b ψ) (hF : RealWave F ψ)
    (m : SpatialRule b s a μ) (hg : innerGain s) (hd : 1 ≤ b.density)
    (p : CloudDipoles b z a μ e) (ha : AreaCount b.side L z)
    (hc : 0 < c) (hb : surveyLevel s (areaConstant L) c ≤ B)
    {D : Set (Torus b.N)} (hD : MeasurableSet D)
    (he : ∀ X ∈ D, ∀ q, c*b.density ≤ pocketCount b (z q) X ∧ B ≤ |cloudMeter b a e q X|) :
    (∫ X in D, ‖F X‖^2) ≤
      Real.exp (-(2 * (surveyFraction c * b.density * Fintype.card Q))) :=
  h.survey_tail hF m hg hd (p.survey m.rad1 ha) hc hb hD he

end CoulombBEC
