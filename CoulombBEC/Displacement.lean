module

public import CoulombBEC.MovingField

/-!
# Fourier cost of a one-particle displacement with no use of the lowest frequency
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {G : FieldFn N} {f : Amp N} {r : Site} {L ℓ : ℝ}

def ChordBound (ℓ : ℝ) (r : Site) (L : ℝ) :=
  ∀ p, ‖waveFn p r - 1‖^2 ≤ L * energy ℓ p

theorem RealWave.translation_sum (h : RealWave G f) (r : Site) :
    HasSum (fun p ↦ ‖waveFn p r - 1‖^2 * occupation f p) (translationCost G r) := by
  have hh (i : Fin N) (_ : i ∈ univ) :
      HasSum (fun x ↦ ‖waveFn (x i) r - 1‖^2 * f x ^ 2)
        (normSq (increment i r G)) := by
    refine (fourier_mass (increment_lp h.lp i r)).congr_fun fun x ↦ ?_
    rw [show increment i r G = (fun X ↦ G (X+place i r) - G X) from rfl,
      fc_difference h.lp,character_place,h.formula,_root_.norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have ht := hasSum_sum hh
  simp only [← sum_mul] at ht
  simpa only [ht.tsum_eq,translationCost] using weighted_occupation
    (fun p ↦ sq_nonneg (‖waveFn p r-1‖)) ht.summable

theorem RealWave.translation_le (h : RealWave G f) (hf : Domain ℓ f)
    (hc : ChordBound ℓ r L) : translationCost G r ≤ L * kinetic ℓ f := by
  refine hasSum_le (fun p ↦ ?_) (h.translation_sum r) (hf.occupation_kinetic.mul_left L)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc p) (occupation_nonneg _ _)

def axisShift (ℓ t : ℝ) (a : Fin 3) : Site :=
  Pi.single a ((t / ℓ : ℝ) : UnitAddCircle)

theorem place_axis (i : Fin N) (a : Fin 3) (ℓ t : ℝ) :
    place i (axisShift ℓ t a) = displacement ℓ t (i,a) := by
  ext ⟨j,c⟩
  by_cases hj : j=i
  · by_cases ha : c=a
    · simp [place,axisShift,displacement,hj,ha]
    simp [place,axisShift,displacement,hj,ha,Pi.single_eq_of_ne]
  simp [place,displacement,hj,Pi.single_eq_of_ne]

theorem axis_chord (ℓ t : ℝ) (a : Fin 3) : ChordBound ℓ (axisShift ℓ t a) (t^2) := by
  intro p
  let x : Config 1 := fun _ ↦ p
  rw [show waveFn p (axisShift ℓ t a) = character x (place 0 (axisShift ℓ t a))
    from (character_place x 0 _).symm,place_axis]
  by_cases ht : t = 0
  · simp [ht,displacement_phase]
  rw [mul_comm,← div_le_iff₀ (sq_pos_of_ne_zero ht),displacement_chord]
  refine (chord_le _ _).trans ?_
  rw [energy_components]
  exact single_le_sum (fun j _ ↦ sq_nonneg ((p j:ℝ)*mesh ℓ)) (mem_univ a)

end CoulombBEC
