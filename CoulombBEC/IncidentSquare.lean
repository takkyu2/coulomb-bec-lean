module

public import CoulombBEC.RelativeTests

/-!
# Second moments of singular short-range fields at particle locations
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {ι : Type} {s : Finset ι}

theorem integral_cap_sum {f : ι → Y → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, Integrable (f i) μ ∧ (∫ y, f i y ∂μ) ≤ c i) :
    Integrable (fun y ↦ ∑ i ∈ s, f i y) μ ∧
    (∫ y, ∑ i ∈ s, f i y ∂μ) ≤ ∑ i ∈ s, c i := by
  refine ⟨integrable_finsetSum _ (fun i hi ↦ (h i hi).1),?_⟩
  rw [integral_finsetSum _ (fun i hi ↦ (h i hi).1)]
  exact sum_le_sum fun i hi ↦ (h i hi).2

theorem square_cap_sum {f : ι → Y → ℝ} {A B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ i ∈ s, Integrable (fun y ↦ f i y ^ 2) μ ∧ (∫ y, f i y ^ 2 ∂μ) ≤ A)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Integrable (fun y ↦ f i y * f j y) μ ∧ (∫ y, f i y * f j y ∂μ) ≤ B) :
    Integrable (fun y ↦ (∑ i ∈ s, f i y)^2) μ ∧
    (∫ y, (∑ i ∈ s, f i y)^2 ∂μ) ≤ s.card * (A + s.card * B) := by
  classical
  have he (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      Integrable (fun y ↦ f i y * f j y) μ ∧
      (∫ y, f i y * f j y ∂μ) ≤ (if i = j then A else 0) + B := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      simp only [← sq]
      exact ⟨(hd i hi).1,(hd i hi).2.trans (le_add_of_nonneg_right hb)⟩
    · simpa [hij] using ho i hi j hj hij
  have hu (i) (hi : i ∈ s) := integral_cap_sum (he i hi)
  have hh := integral_cap_sum hu
  simp only [sq,sum_mul]
  simp only [mul_sum]
  have heq (i) (hi : i ∈ s) :
      (∑ j ∈ s, ((if i = j then A else 0) + B)) = A + s.card * B := by
    simp [sum_add_distrib,hi]
  rw [sum_congr rfl heq,sum_const,nsmul_eq_mul] at hh
  exact hh

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {g : Site → ℝ}

def incident {N : ℕ} (g : Site → ℝ) (i : Fin N) (X : Torus N) :=
  ∑ j ∈ univ.erase i, g (relativeSite i j X)

theorem Ground.incident_sq (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hi : Integrable g volume) (hg : ∀ y, 0 ≤ g y)
    (h2 : Integrable (fun y ↦ g y ^ 2) volume) :
    Integrable (fun X ↦ ∑ i, incident g i X ^ 2) (positionLaw F) ∧
    (∫ X, ∑ i, incident g i X ^ 2 ∂positionLaw F) ≤
      (b.N:ℝ)^2 * (marginalConstant 2 * (∫ y, g y^2) +
        b.N * marginalConstant 3 * (∫ y, g y)^2) := by
  let A := marginalConstant 2 * ∫ y, g y^2
  let B := marginalConstant 3 * (∫ y, g y)^2
  have ha := mul_nonneg (marginalConstant_nn 2)
    (integral_nonneg (fun y ↦ sq_nonneg (g y)) (μ := volume))
  have hb : 0 ≤ B := mul_nonneg (marginalConstant_nn _) (sq_nonneg _)
  have he (i : Fin b.N) (_ : i ∈ univ) :
      Integrable (fun X ↦ incident g i X ^ 2) (positionLaw F) ∧
      (∫ X, incident g i X ^ 2 ∂positionLaw F) ≤ b.N * (A + b.N * B) := by
    let s := univ.erase i
    have hc : (s.card:ℝ) ≤ b.N := by
      exact_mod_cast (card_erase_le.trans (by simp) : s.card ≤ b.N)
    have hd' (j : Fin b.N) (hj : j ∈ s) :=
      h.pair_test hl hd hF (mem_erase.mp hj).1.symm h2 (fun _ ↦ sq_nonneg _)
    have ho (j : Fin b.N) (hj : j ∈ s) (k : Fin b.N) (hk : k ∈ s) (hjk : j ≠ k) :=
      h.triple_test hl hd hF (mem_erase.mp hj).1.symm (mem_erase.mp hk).1.symm hjk
        (hi.mul_prod hi) (fun z ↦ mul_nonneg (hg z.1) (hg z.2))
    simp only [integral_prod_mul,← sq] at ho
    have hm := square_cap_sum (f := fun j X ↦ g (relativeSite i j X))
      (A := A) (s := s) hb hd' ho
    exact ⟨hm.1,hm.2.trans (mul_le_mul hc
      (add_le_add_right (mul_le_mul_of_nonneg_right hc hb) A)
      (add_nonneg ha (by positivity)) (by positivity))⟩
  have hu := integral_cap_sum he
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  refine ⟨hu.1,hu.2.trans_eq ?_⟩
  unfold A B
  ring

end CoulombBEC
