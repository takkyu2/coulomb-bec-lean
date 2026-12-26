module

public import CoulombBEC.Position

/-!
# Locality of the point Coulomb interaction in position space
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {F G H : FieldFn N}

theorem fc_const_ne (c : ℂ) {k : Config N} (hk : k ≠ 0) :
    fc (fun _ ↦ c) k = 0 := by
  let f : FieldFn N := fun _ ↦ c
  have h := fourier_mass (F := f) (memLp_const c)
  have a := h.summable.sum_le_tsum {k,0} (fun _ _ ↦ sq_nonneg _)
  rw [h.tsum_eq, sum_pair hk, fc_zero] at a
  simp [normSq, f] at a
  simpa using a

theorem prob_int (h : MemLp F 2 volume) (k : Config N) :
    Integrable (fun x ↦ character (-k) x * probabilityFn F x) :=
  Integrable.bdd_mul (c := 1) (normSq_int h).ofReal
    (character (-k)).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ (character_norm _ x).le)

/-- Ordered particle pairs, with self-energies removed before summation. -/
def structurePair (F : FieldFn N) (p : Wave) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else
    (fc (probabilityFn F) (transfer i j p)).re

theorem FiniteEnergy.pair_eq (h : FiniteEnergy ℓ F) (p : Wave) :
    pairs (realPart (fc F)) (realPart (fc F)) p +
      pairs (imagPart (fc F)) (imagPart (fc F)) p = structurePair F p := by
  simp only [pairs,structurePair,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  by_cases he : i = j <;> simp [he,corr_field h]

theorem FiniteEnergy.potential_sum (hℓ : 0 < ℓ) (h : FiniteEnergy ℓ F) :
    HasSum (fun p ↦ green ℓ p * structurePair F p / (4 * (N : ℝ)))
      (positionPotential ℓ F) := by
  have hr := interaction_summable hℓ h.parts.1 h.parts.1 (abs_green_le ℓ)
  have hi := interaction_summable hℓ h.parts.2 h.parts.2 (abs_green_le ℓ)
  simp only [← h.pair_eq,mul_add,add_div,positionPotential,interaction]
  exact (hr.hasSum.div_const _).add (hi.hasSum.div_const _)

theorem potential_linear (hℓ : 0 < ℓ) (hF : FiniteEnergy ℓ F) (hG : FiniteEnergy ℓ G)
    (hH : FiniteEnergy ℓ H) (ha : ∀ k : Config N, k ≠ 0 →
      fc (probabilityFn F) k = fc (probabilityFn G) k + fc (probabilityFn H) k) :
    positionPotential ℓ F = positionPotential ℓ G + positionPotential ℓ H := by
  apply (hF.potential_sum hℓ).unique
  refine ((hG.potential_sum hℓ).add (hH.potential_sum hℓ)).congr_fun fun p ↦ ?_
  by_cases hp : p = 0
  · simp [hp]
  rw [← add_div, ← mul_add]
  congr 2
  simp only [structurePair,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · simp
  · rw [ha _ (transfer_ne hij hp),Complex.add_re]

theorem potential_split (hℓ : 0 < ℓ) (hF : FiniteEnergy ℓ F) (hG : FiniteEnergy ℓ G)
    (hH : FiniteEnergy ℓ H) (ha : ∀ x, ‖F x‖ ^ 2 = ‖G x‖ ^ 2 + ‖H x‖ ^ 2) :
    positionPotential ℓ F = positionPotential ℓ G + positionPotential ℓ H := by
  refine potential_linear hℓ hF hG hH fun k _ ↦ ?_
  rw [fc, fc, fc, ← integral_add (prob_int hG.1 k) (prob_int hH.1 k)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [probabilityFn,ha,mul_add])

theorem potential_const (hℓ : 0 < ℓ) (hF : FiniteEnergy ℓ F) (hG : FiniteEnergy ℓ G)
    (a : ℝ) (ha : ∀ x, ‖F x‖ ^ 2 = ‖G x‖ ^ 2 + a) :
    positionPotential ℓ F = positionPotential ℓ G := by
  apply (hF.potential_sum hℓ).unique
  refine (hG.potential_sum hℓ).congr_fun fun p ↦ ?_
  by_cases hp : p = 0
  · simp [hp]
  congr 2
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs with hij
  · rfl
  have hf (k : Config N) (hk : k ≠ 0) :
      fc (probabilityFn F) k = fc (probabilityFn G) k := by
    conv_rhs => rw [← add_zero (fc _ _), ← fc_const_ne (a : ℂ) hk]
    rw [fc,fc,fc,← integral_add (prob_int hG.1 k) (fc_integrable (F := fun _ ↦ (a:ℂ))
      (memLp_const _) k)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [probabilityFn,ha,mul_add])
  rw [hf _ (transfer_ne hij hp)]

end CoulombBEC
