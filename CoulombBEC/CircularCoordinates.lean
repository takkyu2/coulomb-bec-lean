module

public import CoulombBEC.SiteRadius

/-!
# A twelve-element menu of smooth displacements detecting every wrap-around step
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

theorem circle_chord (y : UnitAddCircle) : 4 * ‖y‖ ≤ ‖fourier 1 y - 1‖ := by
  let a := AddCircle.equivIoc 1 (-1/2) y
  have ha : |a.val| ≤ 1/2 := by
    obtain ⟨h₁,h₂⟩ := a.property
    rw [abs_le]
    constructor <;> linarith
  have he : y = (a.val : UnitAddCircle) := AddCircle.coe_equivIoc.symm
  have hx := mul_abs_le_abs_sin (x:=π*a.val) (by
    rw [abs_mul,abs_of_pos pi_pos]
    nlinarith [pi_pos])
  rw [abs_mul,abs_of_pos pi_pos,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at hx
  rw [he,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by rw [abs_one];exact ha),
    fourier_coe_apply,show (2 * (π:ℂ) * Complex.I * (↑(1:ℤ)) * ↑a.val / (↑(1:ℝ))) =
      Complex.I * ((2*π*a.val:ℝ):ℂ) by push_cast;ring,
    Complex.norm_exp_I_mul_ofReal_sub_one,show 2*π*a.val/2 = π*a.val by ring,
    Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ)<2 from zero_lt_two)]
  linarith only [hx]

def cardWave (j : Fin 3) : Wave := Pi.single j 1

theorem cardWave_formula (j : Fin 3) (x : Site) : waveFn (cardWave j) x = fourier 1 (x j) := by
  rw [wave_product,prod_eq_single_of_mem j (mem_univ _)]
  · simp [cardWave]
  · intro i _ hi
    simp [cardWave,Pi.single_eq_of_ne hi]

theorem axis_motion_chord (j : Fin 3) (x y : Site) :
    4 * ‖(x-y) j‖ ≤ ‖waveFn (cardWave j) x - waveFn (cardWave j) y‖ := by
  refine (circle_chord _).trans_eq ?_
  rw [← cardWave_formula]
  symm
  calc
    _ = ‖(waveFn (cardWave j) (x-y)-1) * waveFn (cardWave j) y‖ := by
      rw [sub_mul,one_mul,← wave_translate,sub_add_cancel]
    _ = _ := by rw [norm_mul,wave_norm,mul_one]

abbrev DirectionTest := Fin 3 × Bool × Bool

def componentRead (a : Bool) : ℂ →L[ℝ] ℝ := if a then Complex.reCLM else Complex.imCLM
def componentSign (a : Bool) : ℝ := if a then 1 else -1

def circleRead (ℓ : ℝ) (d : DirectionTest) (x : Site) :=
  (2*ℓ * componentSign d.2.2) * componentRead d.2.1 (waveFn (cardWave d.1) x)

theorem select_component (z : ℂ) :
    ∃ a b, ‖z‖ ≤ 2 * (componentSign b * componentRead a z) := by
  have h (r : ℝ) : ∃ b, |r| = componentSign b * r := by
    by_cases hr : 0 ≤ r
    · exact ⟨true,by simp [componentSign,abs_of_nonneg hr]⟩
    · exact ⟨false,by simp [componentSign,abs_of_neg (lt_of_not_ge hr)]⟩
  rcases le_total |z.re| |z.im| with he|he
  · obtain ⟨b,hb⟩ := h z.im
    refine ⟨false,b,?_⟩
    change ‖z‖ ≤ 2 * (componentSign b * z.im)
    linarith only [Complex.norm_le_abs_re_add_abs_im z,hb,he]
  · obtain ⟨b,hb⟩ := h z.re
    refine ⟨true,b,?_⟩
    change ‖z‖ ≤ 2 * (componentSign b * z.re)
    linarith only [Complex.norm_le_abs_re_add_abs_im z,hb,he]

theorem direction_cover {ℓ : ℝ} (hl : 0 < ℓ) (x y : Site) :
    ∃ d, siteRadius ℓ (x-y) ≤ circleRead ℓ d x - circleRead ℓ d y := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i ↦ ‖(x-y) i‖) univ_nonempty
  have hu : siteRadius ℓ (x-y) ≤ ℓ * (2 * ‖(x-y) j‖) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [radius_sq,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (sum_le_sum (fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (hj i hi) 2)).trans ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    nlinarith
  obtain ⟨a,b,hb⟩ := select_component (waveFn (cardWave j) x - waveFn (cardWave j) y)
  have hh := mul_le_mul_of_nonneg_left ((axis_motion_chord j x y).trans hb) hl.le
  rw [map_sub] at hh
  refine ⟨(j,a,b),?_⟩
  simp only [circleRead]
  nlinarith only [hu,hh,mul_nonneg hl.le (norm_nonneg ((x-y) j))]

end CoulombBEC
