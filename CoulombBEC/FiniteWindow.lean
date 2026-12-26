module

public import CoulombBEC.WindowMass
public import CoulombBEC.MeshIntegral

/-!
# A normalized support window on a finite mesh as an atomic site probability
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {m : ℕ} [NeZero m] {w : Cell m → ℝ} {W ℓ : ℝ}

def atom (w : Cell m → ℝ) (x : Cell m) :=
  w x / (Fintype.card (Cell m):ℝ)

def law (w : Cell m → ℝ) : Measure Site :=
  ∑ x, ENNReal.ofReal (atom w x) • Measure.dirac (meshSite x)

theorem atom_nn (hw : ∀ x, 0 ≤ w x) (x) : 0 ≤ atom w x :=
  div_nonneg (hw _) (Nat.cast_nonneg _)

theorem law_prob (hw : ∀ x, 0 ≤ w x) (hm : (𝔼 x,w x) = 1) :
    IsProbabilityMeasure (law w) := by
  constructor
  have hs : (∑ x,atom w x) = 1 := by
    simp only [atom,← sum_div]
    simpa only [expect_eq_sum_div_card,card_univ] using hm
  rw [law,sum_apply]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ atom_nn hw x),hs,ENNReal.ofReal_one]

theorem law_support (hw : ∀ x, w x ≠ 0 → siteRadius ℓ (meshSite x) ≤ W) :
    ∀ᵐ z ∂law w, siteRadius ℓ z ≤ W := by
  rw [law,ae_finsetSum_measure_iff]
  intro x _
  by_cases hx : w x = 0
  · simp [atom,hx]
  have hf : ∀ᵐ z ∂Measure.dirac (meshSite x), siteRadius ℓ z ≤ W := by
    simpa using hw x hx
  rw [ae_iff] at hf ⊢
  rw [smul_apply,hf,smul_zero]

theorem law_eval (hw : ∀ x, 0 ≤ w x) (f : Site → ℂ) :
    (∫ z,f z ∂law w) = (∑ x,(atom w x:ℂ) * f (meshSite x)) := by
  rw [law,integral_finsetSum_measure (fun _ _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (atom_nn hw x),Complex.real_smul]

end Fluct

end CoulombBEC
