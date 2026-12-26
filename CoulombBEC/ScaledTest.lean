module

public import CoulombBEC.TailTest
public import CoulombBEC.ObservedForm
public import CoulombBEC.Superposition

/-!
# A bounded multiplier for the part of a field large relative to the particle number
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ M : ℝ} {U V : FieldFn N} {dU dV : Axis N → FieldFn N} {s : Torus N → ℝ}

structure ScaledTest (ℓ M : ℝ) (U : FieldFn N) (dU : Axis N → FieldFn N)
    (s : Torus N → ℝ) (V : FieldFn N) (dV : Axis N → FieldFn N) : Prop where
  obs : Observable ℓ V dV
  cont : Continuous s
  nonneg : ∀ X, 0 ≤ s X
  small : ∀ X, s X ≤ 1
  limit : ∀ X, M^2 * s X ≤ ‖U X‖^2
  lower : ∀ X, ‖U X‖^2 ≤ (M^2 + ‖U X‖^2) * s X
  eq : ∀ X, V X = (s X:ℂ) * U X
  bound : ∀ a X, ‖dV a X‖ ≤ 3 * s X * ‖dU a X‖

theorem Observable.scaled_test (h : Observable ℓ U dU) (hM : 0 < M) :
    ∃ s V dV, ScaledTest ℓ M U dU s V dV := by
  obtain ⟨s,V,dV,k⟩ := (h.scale M⁻¹).tail_test
  refine ⟨s,_,_,k.obs.scale M,k.cont,k.nonneg,k.small,?_,?_,?_,?_⟩
  · intro X
    have hx := k.limit X
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)] at hx
    field_simp at hx
    linarith only [hx]
  · intro X
    have hx := k.lower X
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)] at hx
    field_simp at hx
    linarith only [hx]
  · intro X
    rw [k.eq,Complex.ofReal_inv,mul_left_comm,mul_inv_cancel_left₀ (by exact_mod_cast hM.ne')]
  intro a X
  have hx := mul_le_mul_of_nonneg_left (k.bound a X) hM.le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)] at hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
  exact hx.trans_eq (by field_simp)

theorem ScaledTest.norm_le (h : ScaledTest ℓ M U dU s V dV) (X : Torus N) :
    ‖V X‖ ≤ ‖U X‖ := by
  rw [h.eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg X)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.small X)

theorem ScaledTest.small_sq (h : ScaledTest ℓ M U dU s V dV) (X : Torus N) :
    (M*s X)^2 ≤ ‖U X‖^2 := by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (show s X ^ 2 ≤ s X by
    rw [sq]
    exact mul_le_of_le_one_right (h.nonneg X) (h.small X)) (sq_nonneg M)).trans (h.limit X)

theorem ScaledTest.norm_product (h : ScaledTest ℓ M U dU s V dV) (X : Torus N) :
    M * ‖V X‖ ≤ ‖U X‖^2 := by
  rw [h.eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.nonneg X),
    ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_of_sq_le_sq (h.small_sq X) (norm_nonneg _))
    (norm_nonneg _)).trans_eq (sq _).symm

theorem ScaledTest.pair (h : ScaledTest ℓ M U dU s V dV) (F : FieldFn N) :
    pairing F V U = expect F (fun X ↦ s X * ‖U X‖^2) := by
  unfold pairing
  simp only [h.eq,map_mul,Complex.conj_ofReal,mul_assoc,Complex.conj_mul',
    Complex.re_ofReal_mul,← Complex.ofReal_pow,Complex.ofReal_re]

variable {b : Box} {ψ f g : Amp b.N} {F A B : FieldFn b.N} {dA dB : Axis b.N → FieldFn b.N}
    {w : Torus b.N → ℝ}

theorem ScaledTest.form_bound (k : ScaledTest b.side M A dA w B dB)
    (h : Ground b ψ) (hF : RealWave F ψ) (hu : Observable b.side A dA)
    (hf : RealWave (fun X ↦ A X * F X) f) (hg : RealWave (fun X ↦ B X * F X) g) :
    shiftForm b.side (form b.side ψ) g g + fieldConstant * mass g ≤
    9 * (shiftForm b.side (form b.side ψ) f f + fieldConstant * mass f) := by
  rw [h.observed_form hF k.obs k.obs hg hg,h.observed_form hF hu hu hf hf,
    ← hf.norm_mul,← hg.norm_mul,mul_add,mul_sum]
  simp only [pairing_self]
  refine add_le_add (sum_le_sum fun a _ ↦ ?_) ?_
  · rw [← expect_scale]
    refine expect_mono hF.lp ((k.obs.cont.2 a).norm.pow _)
      (continuous_const.mul ((hu.cont.2 a).norm.pow _)) fun X ↦ ?_
    have hh := (k.bound a X).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 3)
        (k.small X)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans_eq (by ring)
  · have he := expect_mono hF.lp (k.obs.cont.1.norm.pow 2) (hu.cont.1.norm.pow 2)
      (fun X ↦ pow_le_pow_left₀ (norm_nonneg _) (k.norm_le X) 2)
    exact (mul_le_mul_of_nonneg_left he fieldConstant_pos.le).trans (le_mul_of_one_le_left
      (mul_nonneg fieldConstant_pos.le (expect_nonneg _ (fun _ ↦ sq_nonneg _))) (by norm_num))

end CoulombBEC
