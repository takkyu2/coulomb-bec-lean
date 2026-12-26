module

public import CoulombBEC.ChartAlgebra
public import CoulombBEC.StrainJet
public import CoulombBEC.FluxCurl

/-!
# Smooth physical vector fields generate the jets used by the weak commutators
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff

variable {N : ℕ} {ℓ : ℝ} {U V : FieldFn N} {u : Torus N → ℝ}

def complexifyField (u : Torus N → ℝ) : FieldFn N := fun X ↦ u X

theorem BoxSmooth.cplx (hu : BoxSmooth ℓ u) : BoxSmooth ℓ (complexifyField u) :=
  Complex.ofRealCLM.contDiff.comp hu

theorem BoxSmooth.d_cplx (hu : BoxSmooth ℓ u) (hl : 0 < ℓ) (a : Axis N) :
    axisD ℓ a (complexifyField u) = complexifyField (axisD ℓ a u) := by
  funext X
  exact (hu.slope hl a X).ofReal_comp.deriv

theorem BoxSmooth.bdd (hu : BoxSmooth ℓ U) (hl : 0 < ℓ) : BoundedWave U :=
  ⟨(hu.cont hl).aestronglyMeasurable,
    (HasCompactSupport.of_compactSpace U).exists_bound_of_continuous (hu.cont hl)⟩

def pD (ℓ : ℝ) (a : Axis N) (U : FieldFn N) := (-Complex.I) • axisD ℓ a U

theorem BoxSmooth.p (hu : BoxSmooth ℓ U) (a : Axis N) : BoxSmooth ℓ (pD ℓ a U) :=
  (hu.d a).scale _

theorem BoxSmooth.jet (hu : BoxSmooth ℓ U) (hl : 0 < ℓ) (a : Axis N) :
    AxisJet ℓ a U (pD ℓ a U) := by
  apply AxisJet.mk' (hu.bdd hl) ((hu.p a).bdd hl)
  intro X t
  rw [pD,Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
  exact hu.slope_at hl a X t

def vectorJet (hl : 0 < ℓ) (v : VectorWave N) (hv : ∀ a, BoxSmooth ℓ (v a)) :
    StrainJet ℓ N where
  val := v
  d a c := pD ℓ c (v a)
  dd a c k := pD ℓ k (pD ℓ c (v a))
  ddd a c k := pD ℓ k (pD ℓ k (pD ℓ c (v a)))
  first a c := (hv a).jet hl c
  second a c k := ((hv a).p c).jet hl k
  third a c k := (((hv a).p c).p k).jet hl k

def skewField (hl : 0 < ℓ) (M : Axis N → Axis N → FieldFn N)
    (hm : ∀ a c, BoxSmooth ℓ (M a c)) (hs : ∀ a c, M c a = - M a c) : SkewJet ℓ N where
  val := M
  d a c := pD ℓ c (M a c)
  skew := hs
  diff a c := (hm a c).jet hl c

@[fun_prop] theorem ofReal_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {n : WithTop ℕ∞} (h : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ (f x:ℂ)) := Complex.ofRealCLM.contDiff.comp h

theorem BoxSmooth.phase (ℓ : ℝ) (k : Config N) : BoxSmooth ℓ (character k) := by
  unfold BoxSmooth
  simp only [Function.comp_def,character_formula,wrap,fourier_coe_apply]
  fun_prop

theorem phase_d (ℓ : ℝ) (k : Config N) (a : Axis N) :
    axisD ℓ a (character k) =
      (Complex.I * (component ℓ k a:ℂ)) • (character k : FieldFn N) := by
  funext X
  have h := ((AxisJet.phase ℓ a k).diff X 0).deriv
  simp only [disp_zero,add_zero,Pi.smul_apply,smul_eq_mul,← mul_assoc] at h
  exact h

theorem phase_pD (ℓ : ℝ) (k : Config N) (a : Axis N) :
    pD ℓ a (character k) = (component ℓ k a:ℂ) • (character k : FieldFn N) := by
  rw [pD,phase_d,smul_smul,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]

end CoulombBEC
