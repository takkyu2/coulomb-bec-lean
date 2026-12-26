module

public import CoulombBEC.Fields
public import CoulombBEC.Current

/-!
# Integration by parts against the shifted longitudinal current at one particle
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {ψ v : Amp b.N} {F V : FieldFn b.N} {dV : Axis b.N → FieldFn b.N}

theorem single_phase (ℓ : ℝ) (p : Wave) (i : Fin N) :
    Observable ℓ (fun X ↦ character (kick i p) X) (fun a X ↦
      if a.1 = i then densityDeriv ℓ p a X else 0) := by
  apply (Observable.phase (ℓ := ℓ) (-kick i p)).congr
  · simp
  rintro ⟨k,a⟩ X
  by_cases h : k = i <;> simp [densityDeriv,h,component]

theorem pairing_phase (F U : FieldFn N) (i k : Fin N) (p : Wave) :
    pairing F (fun X ↦ character (kick i p) X * U X) (fun X ↦ character (kick k p) X) =
    pairing F U (fun X ↦ character (-transfer i k p) X) := by
  unfold pairing
  congr 1
  ext X
  dsimp only
  rw [map_mul,← character_neg,transfer,neg_sub,sub_eq_add_neg,character_add]
  congr 1
  ac_rfl

theorem phase_entry (F U W : FieldFn N) (ℓ : ℝ) (p : Wave) (i k : Fin N) (a : Fin 3)
    (hF : MemLp F 2 volume) (hu : Continuous U) (hw : Continuous W) :
    pairing F (fun X ↦ (if k = i then densityDeriv ℓ p (k,a) X else 0) * U X +
      character (kick i p) X * W X) (densityDeriv ℓ p (k,a)) =
    (if k = i then ((p a:ℝ)*mesh ℓ)^2 * pairing F U (fun _ ↦ 1) else 0) -
      ((p a:ℝ)*mesh ℓ) * pairing F W (fun X ↦ character (-transfer i k p) X) := by
  have hd := (density_observable N ℓ p).cont.2 (k,a)
  have hh : Continuous (fun X ↦ (if k = i then densityDeriv ℓ p (k,a) X else 0) * U X) := by
    split_ifs
    · exact hd.mul hu
    · exact continuous_const.mul hu
  rw [pairing_swap,pairing_add hF hd hh
    (show Continuous (fun X ↦ character (kick i p) X * W X) from (character _).continuous.mul hw),
    pairing_swap _ _ (fun X ↦ character (kick i p) X * W X)]
  have he : densityDeriv ℓ p (k,a) =
      fun X ↦ (-((p a:ℝ) * mesh ℓ):ℝ) * character (kick k p) X := by
    ext X
    simp [densityDeriv]
  rw [he,pairing_scale F (fun X ↦ character (kick i p) X * W X),pairing_phase]
  by_cases e : k = i
  · subst k
    simp only [ite_true]
    have ha : pairing F (fun X ↦ ((-((p a:ℝ) * mesh ℓ):ℝ):ℂ) * character (kick i p) X)
        (fun X ↦ ((-((p a:ℝ) * mesh ℓ):ℝ):ℂ) * character (kick i p) X * U X) =
      ((p a:ℝ)*mesh ℓ)^2 * pairing F U (fun _ ↦ 1) := by
      simp only [mul_assoc]
      rw [pairing_scale,pairing_swap,pairing_scale,pairing_phase]
      simp only [transfer,sub_self,neg_zero,character_zero]
      ring
    rw [ha]
    ring
  simp [e,pairing,expect,sub_eq_add_neg]

theorem Ground.tagged_current (h : Ground b ψ) (hF : RealWave F ψ)
    (hv : Observable b.side V dV) (hv' : RealWave (fun X ↦ V X * F X) v)
    (p : Wave) (i : Fin b.N) :
    dot v (move (kick i p) (current b.side p ψ)) =
      energy b.side p * pairing F V (fun _ ↦ 1) -
      ∑ k, ∑ a : Fin 3, ((p a:ℝ)*mesh b.side) *
        pairing F (dV (k,a)) (fun X ↦ character (-transfer i k p) X) := by
  have hvd : Domain b.side v := by
    obtain ⟨w,hw,hW⟩ := hv.real_wave h.1 hF
    exact hW.unique hv' ▸ hw
  have ht : RealWave (fun X ↦ character (kick i p) X * V X * F X) (move (-kick i p) v) := by
    simpa only [neg_neg,mul_assoc] using hv'.move (-kick i p)
  have he := continuity_equation b.side_pos h.eigen.regular (hvd.move (-kick i p))
    (form b.side ψ) p
  rw [h.stationary ((hvd.move _).density _),zero_add,shiftForm_swap] at he
  rw [← neg_neg (kick i p),← dot_adjoint,dot_swap,← he,
    h.observed_form hF ((single_phase _ _ _).mul hv) (density_observable _ _ _) ht
      (hF.density p),Fintype.sum_prod_type]
  simp only [fun k a ↦ phase_entry F V (dV (k,a)) b.side p i k a hF.lp hv.cont.1 (hv.cont.2 _),
    sum_sub_distrib,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true,← sum_mul,
    energy_components]

end CoulombBEC
