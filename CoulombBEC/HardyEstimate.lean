module

public import CoulombBEC.HardyRow
public import CoulombBEC.Fatou

/-!
# A local many-centre Hardy estimate without a spectator-count factor on the gradient
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i : Fin N} {F G : FieldFn N} {P : Three → FieldFn N}

theorem ScalarJet.estimate {a : Axis N} {u v : Torus N → ℝ}
    (h : ScalarJet ℓ a u v) (hf : Derivative (axisLine ℓ a) F G) :
    Integrable (fun X ↦ (2*v X - u X^2)*‖F X‖^2) volume ∧
      (∫ X, (2*v X - u X^2)*‖F X‖^2) ≤ 4*normSq G := by
  have hi := (h.slope_int hf.1).const_mul (2:ℝ)
  have hj := h.value_int hf.1
  simp only [sub_mul,mul_assoc]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,integral_const_mul]
  have hh := h.divergence hf
  unfold expect at hh
  linarith

theorem softRow_estimate (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (hε : 0 < ε)
    (hf : ∀ a, Derivative (axisLine ℓ (i,a)) F (P a))
    (hc : Integrable (fun X ↦ crossed (ballKernel ℓ R 1) i X * ‖F X‖^2) volume) :
    Integrable (fun X ↦ softRow ℓ R ε i X * ‖F X‖^2) volume ∧
    expect F (softRow ℓ R ε i) ≤ 4*(∑ a, normSq (P a)) + 12/R^2*normSq F +
      13 * expect F (crossed (ballKernel ℓ R 1) i) := by
  let D := fun a X ↦ (2*hardyDiagonal ℓ R ε i a X - hardyField ℓ R ε i a X ^ 2)*‖F X‖^2
  have hD : Integrable (fun X ↦ ∑ a, D a X) volume ∧
      (∫ X, ∑ a, D a X) ≤ ∑ a, 4*normSq (P a) :=
    integral_cap_sum (fun a _ ↦ (hardy_jet hl hr hs hε i a).estimate (hf a))
  let f := fun X ↦ (∑ a, D a X) + 12/R^2 * ‖F X‖^2 +
    13 * (crossed (ballKernel ℓ R 1) i X * ‖F X‖^2)
  have hm := (hf 0).1
  have hb := (normSq_int hm).const_mul (12/R^2)
  have hn := hc.const_mul (13:ℝ)
  have hi : Integrable f volume := (hD.1.add hb).add hn
  have he (X) : softRow ℓ R ε i X * ‖F X‖^2 ≤ f X := by
    simpa only [f,D,add_mul,sum_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right (softRow_le hl hr hε i X) (sq_nonneg ‖F X‖)
  have hv := hi.mono_nonneg ((softRow_meas ℓ R ε i).aestronglyMeasurable.mul
    (normSq_int hm).aestronglyMeasurable) (ae_of_all _ fun X ↦
      mul_nonneg (softRow_nn _ _ hε i X) (sq_nonneg _)) (ae_of_all _ he)
  refine ⟨hv,(integral_mono hv hi he).trans ?_⟩
  unfold f expect normSq
  rw [integral_add (f := fun X ↦ (∑ a, D a X) + 12/R^2 * ‖F X‖^2) (hD.1.add hb) hn,integral_add hD.1 hb,integral_const_mul,integral_const_mul,
    mul_sum]
  exact add_le_add (add_le_add hD.2 le_rfl) le_rfl

theorem hardy_incident (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2)
    (hf : ∀ a, Derivative (axisLine ℓ (i,a)) F (P a))
    (hc : Integrable (fun X ↦ crossed (ballKernel ℓ R 1) i X * ‖F X‖^2) volume) :
    let g := ballKernel ℓ R 1
    Integrable (fun X ↦ incident g i X^2 * ‖F X‖^2) volume ∧
    expect F (fun X ↦ incident g i X^2) ≤ 4*(∑ a, normSq (P a)) + 12/R^2*normSq F +
      14 * expect F (crossed g i) := by
  have he (n : ℕ) := softRow_estimate hl hr hs (show 0 < 1/((n:ℝ)+1) by positivity) hf hc
  have hm := (hf 0).1
  have hh := fatou_upper
    (f := fun n X ↦ softRow ℓ R (1/((n:ℝ)+1)) i X * ‖F X‖^2)
    (g := fun X ↦ incident (ballKernel ℓ R 0) i X * ‖F X‖^2)
    (fun n ↦ (he n).1)
    (fun n X ↦ mul_nonneg (softRow_nn _ _ (by positivity) _ _) (sq_nonneg _))
    (fun n ↦ (he n).2)
    ((incident_meas (ballKernel_meas _ _ _) i).aestronglyMeasurable.mul
      (normSq_int hm).aestronglyMeasurable)
    (fun X ↦ mul_nonneg (sum_nonneg fun _ _ ↦ ballKernel_nn _ _ _ _) (sq_nonneg _))
    (fun X ↦ (softRow_limit ℓ R i X).mul_const _)
  have hi (X : Torus N) : incident (ballKernel ℓ R 1) i X^2 =
      crossed (ballKernel ℓ R 1) i X + incident (ballKernel ℓ R 0) i X := by
    unfold incident crossed
    rw [← off_eq_sq]
    simp only [ballKernel_sq]
  dsimp only [expect]
  simp_rw [hi,add_mul]
  refine ⟨hc.add hh.1,?_⟩
  rw [integral_add hc hh.1]
  have hx := hh.2
  unfold expect at hx
  linarith

end CoulombBEC
