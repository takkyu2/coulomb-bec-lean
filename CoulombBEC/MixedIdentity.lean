module

public import CoulombBEC.ProductForms

/-!
# Mixed second derivatives in weak form from the character basis
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a k : Axis N} {U V Z X Y P Q S T : FieldFn N}

theorem Derivative.const (L : ShiftLine N) (v : ℂ) :
    Derivative L (fun _ ↦ v) 0 := by
  refine ⟨memLp_const _,?_⟩
  have he : stepQuot L (fun _ ↦ v) = fun _ ↦ (0 : FieldFn N) := by
    funext t x
    simp [stepQuot]
  rw [he]
  exact Strong.fixed (memLp_const _)

theorem Derivative.phase (ℓ : ℝ) (a : Axis N) (v : Config N) :
    Derivative (axisLine ℓ a) (character v)
      (fun X ↦ (component ℓ v a:ℂ)*character v X) := by
  simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_zero,mul_one,zero_add]
    using (AxisJet.phase ℓ a v).product (Derivative.const (axisLine ℓ a) 1)

theorem Derivative.axis_fc (h : Derivative (axisLine ℓ a) X P) (v : Config N) :
    fc P v = (component ℓ v a : ℂ)*fc X v := by
  have he := (Derivative.phase ℓ a v).ibp h
  simp only [fc,character_neg]
  rw [show (∫ x, conj (character v x)*P x) = wavePair (character v) P from rfl,
    ← he,wavePair,← integral_const_mul]
  simp only [map_mul,Complex.conj_ofReal,mul_assoc]

theorem Derivative.curl (hp : Derivative (axisLine ℓ a) X P)
    (hq : Derivative (axisLine ℓ k) X Q)
    (hs : Derivative (axisLine ℓ a) Y S) (ht : Derivative (axisLine ℓ k) Y T) :
    wavePair P T = wavePair Q S := by
  rw [wavePair,wavePair,← (fourier_prod hp.2.lim ht.2.lim).tsum_eq,
    ← (fourier_prod hq.2.lim hs.2.lim).tsum_eq]
  refine tsum_congr fun v ↦ ?_
  rw [hp.axis_fc,hq.axis_fc,hs.axis_fc,ht.axis_fc,map_mul,map_mul,
    Complex.conj_ofReal,Complex.conj_ofReal]
  ring

theorem AxisJet.curl (hv : AxisJet ℓ a U V) (hz : AxisJet ℓ k U Z)
    (hp : Derivative (axisLine ℓ a) X P) (hq : Derivative (axisLine ℓ k) X Q)
    (hs : Derivative (axisLine ℓ a) Y S) (ht : Derivative (axisLine ℓ k) Y T) :
    testPair U Q S + testPair V Q Y = testPair U P T + testPair Z P Y := by
  have he := hq.curl hp (hz.product ht) (hv.product hs)
  erw [wavePair_add hq.2.lim (hv.val.lp hs.2.lim) (hv.coeff.lp hs.1),
    wavePair_add hp.2.lim (hz.val.lp ht.2.lim) (hz.coeff.lp ht.1)] at he
  exact he

theorem BoundedWave.conjugated (h : BoundedWave U) :
    BoundedWave (fun X ↦ conj (U X)) := by
  obtain ⟨C,hc⟩ := h.bound
  exact ⟨Complex.continuous_conj.comp_aestronglyMeasurable h.meas,
    C,fun X ↦ (Complex.norm_conj _).trans_le (hc X)⟩

theorem AxisJet.adjoint (h : AxisJet ℓ a U V) :
    AxisJet ℓ a (fun X ↦ conj (U X)) (fun X ↦ -conj (V X)) := by
  apply AxisJet.mk' h.val.conjugated
  · simpa only [Pi.smul_def,smul_eq_mul,neg_one_mul] using h.coeff.conjugated.smul (-1)
  intro X t
  have he := (h.diff X t).star
  change HasDerivAt (fun s ↦ conj (U (X+displacement ℓ s a)))
    (conj (Complex.I * V (X+displacement ℓ t a))) t at he
  rwa [map_mul,Complex.conj_I,neg_mul,← mul_neg] at he

theorem testPair_adj (U X Y : FieldFn N) :
    conj (testPair (fun x ↦ conj (U x)) X Y) = testPair U Y X := by
  rw [testPair_apply,testPair_apply,← integral_conj]
  simp only [map_mul,Complex.conj_conj]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem testPair_neg (U X Y : FieldFn N) :
    testPair (fun x ↦ -U x) X Y = -testPair U X Y := by
  simp only [testPair_apply,neg_mul,mul_neg,integral_neg]

theorem AxisJet.curl_left (hv : AxisJet ℓ a U V) (hz : AxisJet ℓ k U Z)
    (hp : Derivative (axisLine ℓ a) X P) (hq : Derivative (axisLine ℓ k) X Q)
    (hs : Derivative (axisLine ℓ a) Y S) (ht : Derivative (axisLine ℓ k) Y T) :
    testPair U P T - testPair V X T = testPair U Q S - testPair Z X S := by
  have he := congrArg (starRingEnd ℂ) (hv.adjoint.curl hz.adjoint hs ht hp hq)
  simpa only [testPair_neg,map_add,map_neg,testPair_adj,sub_eq_add_neg] using he

end CoulombBEC
