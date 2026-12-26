module

public import CoulombBEC.FourthTail
public import CoulombBEC.IntegralBudget

/-!
# Particle sampling of bounded kernels using only first moments
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {δ : ℝ} {i j k : Fin b.N}

theorem Ground.incidence_upper (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) {g : Site → ℝ} (hg : ∀ y, 0 ≤ g y) {A B : ℝ}
    (ha : 0 ≤ A) (hu : ∀ y, g y ≤ A) (hi : IntBudget volume g (B / b.side^3)) :
    IntBudget (positionLaw F) (incidence b g) (b.N *
      (marginalConstant 2 * (A*B) / b.density + marginalConstant 3 * B^2)) := by
  have hp := b.vol_pos
  have hn := b.num_pos
  have hs := b.side_pos
  have hx : IntBudget volume (fun y ↦ g y ^ 2) (A*B / b.side^3) := by
    rw [mul_div_assoc]
    refine (hi.scale ha).mono_ae ((hi.1.aemeasurable.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ⟨sq_nonneg _,?_⟩)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hu y) (hg _)
  obtain ⟨ht,he⟩ := h.incident_sq hl hd hF hi.1 hg hx.1
  have hy : incidence b g = fun X ↦ (∑ i : Fin b.N, incident g i X ^ 2) / b.density^2 := by
    funext X
    simp only [incidence,div_pow,sum_div]
  rw [hy]
  refine ⟨ht.div_const _,?_⟩
  rw [integral_div]
  have hm := he.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hx.2 (marginalConstant_nn _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg hg) hi.2 2)
      (mul_nonneg hn.le (marginalConstant_nn _)))) (sq_nonneg _))
  exact (div_le_div_of_nonneg_right hm (sq_nonneg _)).trans_eq
    (incidence_scale hp hn (marginalConstant 2) (marginalConstant 3) (A*B) B)

def tailSlice (ℓ δ : ℝ) (z : Site) := δ^2 * fourthTail ℓ δ z

theorem tailSlice_nn (ℓ δ : ℝ) (z : Site) : 0 ≤ tailSlice ℓ δ z :=
  mul_nonneg (sq_nonneg _) (fourthTail_nn _ _ _)

theorem tailSlice_incident (ℓ δ : ℝ) {N : ℕ} (k : Fin N) (X : Torus N) :
    incident (tailSlice ℓ δ) k X = δ^2 * incident (fourthTail ℓ δ) k X := by
  simp only [incident,tailSlice,mul_sum]

theorem tailSlice_cap {ℓ : ℝ} (hl : 0 < ℓ) (hd : 0 < δ) (hs : δ < ℓ/4) (z : Site) :
    tailSlice ℓ δ z ≤ 2/δ^2 := by
  have hv : annKernel ℓ δ (ℓ/4) z^2 ≤ (δ^4)⁻¹ := by
    rw [annKernel_sq,annPower]
    by_cases ht : siteRadius ℓ z ∈ Set.Ioc δ (ℓ/4)
    · rw [Set.indicator_of_mem ht,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hd.le ht.1.le 4) |>.trans_eq
        (one_div _)
    rw [Set.indicator_of_notMem ht]
    positivity
  have ha : (4 / ℓ)^4 ≤ (δ^4)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by field_simp; linarith) 4
  refine (mul_le_mul_of_nonneg_left (add_le_add hv ha) (sq_nonneg δ)).trans_eq ?_
  field_simp
  norm_num

def tailExpense (d δ : ℝ) :=
  marginalConstant 2 * (2/δ^2 * ((4*π+64)*δ)) / d +
    marginalConstant 3 * ((4*π+64)*δ)^2

theorem Ground.tail_incidence (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hδ : 0 < δ) (hs : δ < b.side/4) :
    IntBudget (positionLaw F) (incidence b (tailSlice b.side δ)) (b.N * tailExpense b.density δ) := by
  have hp := b.side_pos
  have hh : IntBudget volume (fourthTail b.side δ) ((4*π+64)/(b.side^3*δ)) :=
    fourthTail_integral hp hδ hs
  exact h.incidence_upper hl hd hF (tailSlice_nn _ _) (by positivity : 0 ≤ 2/δ^2)
    (tailSlice_cap hp hδ hs) ((hh.scale (sq_nonneg δ)).weaken (le_of_eq (by field_simp)))

end CoulombBEC
