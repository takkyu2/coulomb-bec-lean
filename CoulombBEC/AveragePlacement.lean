module

public import CoulombBEC.ProductChoice

/-!
# Pair and one-body costs of an independent placement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ι : Type} [Fintype ι] {L : ι → Site → ℂ} {U : Site → ℝ}
    {p : Fin b.N → Option ι → ℝ} {a : Fin b.N → Option ι}
    {s : Finset (Fin b.N)} {k : Fin b.N} {E c : ℝ}

def placementPrice (b : Box) (c : ℝ) (L : ι → Site → ℂ) (U : Site → ℝ)
    (X : Torus b.N) (p : Fin b.N → Option ι → ℝ) :=
  (∑ i, ∑ v, relocationFee c v * p i v) + (4*b.density)⁻¹ *
    ∑ i, ∑ j ∈ univ.erase i,
      independentPayoff (p i) (p j) (readPair L U (site X i) (site X j))

theorem price_empty (X : Torus b.N) :
    placementPrice b c L U X (mixedLaw p ∅ a) =
      (∑ i, relocationFee c (a i)) + menuEnergy b L U a X := by
  classical
  simp only [placementPrice,mixedLaw_empty,menuEnergy,pairRead]
  simp [mixedLaw,mul_ite]

theorem price_step (hk : k ∉ s) (hp : ∑ r, p k r = 1) (X : Torus b.N) :
    ∑ r, placementPrice b c L U X (mixedLaw p s (Function.update a k r)) * p k r =
      placementPrice b c L U X (mixedLaw p (insert k s) a) := by
  simp only [placementPrice,add_mul,sum_add_distrib,mul_assoc (4*b.density)⁻¹,← mul_sum]
  congr 1
  · simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    simpa only [sum_mul] using mixedLaw_fee (a:=a) (i:=i) hk hp (relocationFee c)
  · congr 1
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    exact mixedLaw_average hk hp (ne_of_mem_erase hj).symm _

end CoulombBEC
