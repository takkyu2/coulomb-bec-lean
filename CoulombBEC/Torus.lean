module

public import CoulombBEC.Bilinear

/-!
# The full labelled position torus with probability Haar measure
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset UnitAddTorus

namespace CoulombBEC

open scoped ENNReal ComplexConjugate lp

/-- Unit coordinates. Physical positions are obtained by multiplication by ℓ. -/
abbrev Torus (N : ℕ) := UnitAddTorus (Axis N)
abbrev FieldFn (N : ℕ) := Torus N → ℂ

scoped instance circleVol : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
scoped instance circleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
scoped instance circleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {N : ℕ} {F G : FieldFn N} {f : Amp N}

def flatten (N : ℕ) : Config N ≃ (Axis N → ℤ) := (Equiv.curry (Fin N) (Fin 3) ℤ).symm

@[simp] theorem flatten_apply (k : Config N) (i : Axis N) :
    flatten N k i = k i.1 i.2 := rfl

def character (k : Config N) := mFourier (flatten N k)

theorem character_formula (k : Config N) (x : Torus N) :
    character k x = ∏ i, fourier (k i.1 i.2) (x i) := rfl

theorem character_norm (k : Config N) (x : Torus N) : ‖character k x‖ = 1 := by
  simp only [character_formula, norm_prod, fourier_apply, Circle.norm_coe, prod_const_one]

@[simp] theorem character_zero (x : Torus N) : character 0 x = 1 := by
  change mFourier 0 x = _
  rw [mFourier_zero, ContinuousMap.one_apply]

theorem character_neg (k : Config N) (x : Torus N) :
    character (-k) x = conj (character k x) := mFourier_neg (n := flatten N k)

theorem character_add (k l : Config N) (x : Torus N) :
    character (k+l) x = character k x * character l x :=
  mFourier_add (m := flatten N k) (n := flatten N l)

theorem character_translate (k : Config N) (x y : Torus N) :
    character k (x+y) = character k x * character k y := by
  simp only [character_formula, Pi.add_apply, fourier_apply, smul_add, AddCircle.toCircle_add,
    Circle.coe_mul, prod_mul_distrib]

theorem character_inv (k : Config N) (x : Torus N) : character k (-x) = character (-k) x := by
  simp only [character_formula, Pi.neg_apply, fourier_apply, smul_neg, neg_smul]

def fc (F : FieldFn N) (k : Config N) : ℂ := ∫ x, character (-k) x * F x

def normSq (F : FieldFn N) := ∫ x, ‖F x‖ ^ 2

theorem fc_eq (F : FieldFn N) (k : Config N) : fc F k = mFourierCoeff F (flatten N k) := rfl

@[simp] theorem fc_zero (F : FieldFn N) : fc F 0 = ∫ x, F x := by simp [fc]

theorem fc_congr (h : F =ᵐ[volume] G) : fc F = fc G := by
  ext k
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem fc_toLp (h : MemLp F 2 volume) (k : Config N) :
    mFourierBasis.repr (h.toLp F) (flatten N k) = fc F k := by
  rw [mFourierBasis_repr, ← fc_eq, fc_congr h.coeFn_toLp]

theorem fc_unique (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (h : fc F = fc G) :
    F =ᵐ[volume] G := by
  have he : hF.toLp F = hG.toLp G := by
    apply mFourierBasis.repr.injective
    ext j
    obtain ⟨k,rfl⟩ := (flatten N).surjective j
    rw [fc_toLp hF, fc_toLp hG, h]
  exact hF.coeFn_toLp.symm.trans (he.symm ▸ hG.coeFn_toLp)

theorem fourier_mass (hF : MemLp F 2 volume) :
    HasSum (fun k ↦ ‖fc F k‖ ^ 2) (normSq F) := by
  have hh := (flatten N).hasSum_iff.mpr (hasSum_sq_mFourierCoeff (hF.toLp F))
  change HasSum (fun k ↦ ‖fc (hF.toLp F) k‖ ^ 2) _ at hh
  rw [fc_congr hF.coeFn_toLp] at hh
  convert hh using 1
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx]

theorem fourier_prod (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    HasSum (fun k ↦ conj (fc F k) * fc G k) (∫ x, conj (F x) * G x) := by
  have hh := (flatten N).hasSum_iff.mpr (hasSum_prod_mFourierCoeff (hF.toLp F) (hG.toLp G))
  change HasSum (fun k ↦ conj (fc (hF.toLp F) k) * fc (hG.toLp G) k) _ at hh
  rw [fc_congr hF.coeFn_toLp,fc_congr hG.coeFn_toLp] at hh
  convert hh using 1
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp,hG.coeFn_toLp] with x hx hy
  rw [hx,hy]

theorem fourier_exists {u : State N} (hu : Summable fun k ↦ ‖u k‖ ^ 2) :
    ∃ F : FieldFn N, MemLp F 2 volume ∧ fc F = u := by
  let v := fun i ↦ u ((flatten N).symm i)
  have hv : Memℓp v 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    rw [show (2:ℝ≥0∞).toReal = (↑(2:ℕ) : ℝ) by norm_num]
    simp only [Real.rpow_natCast]
    exact (flatten N).symm.summable_iff.mpr hu
  let w : ℓ²((Axis N → ℤ), ℂ) := ⟨v,hv⟩
  let F := mFourierBasis.repr.symm w
  refine ⟨F,Lp.memLp F,?_⟩
  ext k
  rw [fc_eq, ← mFourierBasis_repr]
  dsimp only [F]
  rw [LinearIsometryEquiv.apply_symm_apply]
  change v (flatten N k) = _
  simp [v]

end CoulombBEC
