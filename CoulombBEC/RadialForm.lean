module

public import CoulombBEC.GaugeDerivative

/-!
# Radial contraction of a pair in the full point-charge potential form
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {F G : FieldFn N}

def radialField (F G : FieldFn N) : FieldFn N := fun X ↦ pairRadius (F X) (G X)

theorem radial_norm (F G : FieldFn N) (X : Torus N) :
    ‖radialField F G X‖ = pairRadius (F X) (G X) := by
  rw [radialField,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pairRadius_nn _ _)]

theorem radial_norm_sq (F G : FieldFn N) (X : Torus N) :
    ‖radialField F G X‖^2 = ‖F X‖^2 + ‖G X‖^2 := by
  rw [radial_norm,pairRadius_sq]

theorem radial_norm_diff (F G : FieldFn N) (X Y : Torus N) :
    ‖radialField F G X - radialField F G Y‖^2 =
      (pairRadius (F X) (G X) - pairRadius (F Y) (G Y))^2 := by
  simp only [radialField,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem radial_lp (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    MemLp (radialField F G) 2 volume := by
  have hc : Continuous (fun x : ℂ × ℂ ↦ (pairRadius x.1 x.2:ℂ)) := by
    unfold pairRadius
    fun_prop
  refine (hF.norm.add hG.norm).mono (hc.comp_aestronglyMeasurable
    (hF.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)) (ae_of_all _ fun X ↦ ?_)
  rw [radial_norm,Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [pairRadius_sq,add_sq]
  linarith only [mul_nonneg (norm_nonneg (F X)) (norm_nonneg (G X))]

theorem radial_mass (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    normSq (radialField F G) = normSq F + normSq G := by
  simp_rw [normSq,radial_norm_sq]
  exact integral_add (normSq_int hF) (normSq_int hG)

theorem RealWave.finiteEnergy (h : RealWave F f) (hf : Domain ℓ f) : FiniteEnergy ℓ F := by
  refine ⟨h.lp,?_⟩
  simpa [h.formula] using hf.2

theorem RealWave.potential (h : RealWave F f) (ℓ : ℝ) :
    positionPotential ℓ F = interaction (green ℓ) f f := by
  have he : fc F = embed f := funext h.formula
  rw [positionPotential,he]
  change interaction (green ℓ) f f + interaction (green ℓ) (0 : Amp N) 0 = _
  simp [interaction,pairs,corr]

end CoulombBEC
