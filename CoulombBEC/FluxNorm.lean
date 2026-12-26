module

public import CoulombBEC.LongSecond

/-!
# The total squared kinetic flux comes from the contact deficit and tagged fourth moment
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {A F G : FieldFn N}

theorem normSq_scale_exact (r : ℝ) (F : FieldFn N) :
    normSq (fun X ↦ (r:ℂ)*F X) = r^2 * normSq F := by
  simp only [normSq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_const_mul]

theorem kineticFlux_bound (hf : MemLp F 2 volume) (hg : MemLp G 2 volume)
    (hh : MemLp (fun X ↦ F X/A X*F X) 2 volume) (t : ℝ) :
    normSq (kineticFlux t A F G) ≤
      16 * normSq G + 4*t^2 * normSq F + 2 * normSq (fun X ↦ F X/A X*F X) := by
  have he := normSq_diff (hg.const_mul (2:ℂ)) (hf.const_mul ((-t:ℝ):ℂ))
  simp only [Complex.ofReal_neg,neg_mul,sub_neg_eq_add] at he
  have hj : normSq (fun X ↦ ((2:ℂ)*G X)) = 4*normSq G := by
    simpa using (show normSq (fun X ↦ ((2:ℝ):ℂ)*G X) = 4*normSq G by
      rw [normSq_scale_exact];norm_num)
  rw [hj,show normSq (fun X ↦ -((t:ℂ)*F X)) = t^2 * normSq F by
      simpa only [normSq,norm_neg] using normSq_scale_exact t F] at he
  have hx := normSq_diff (show MemLp (fun X ↦ 2 * G X + (t:ℂ)*F X) 2 volume from
    (hg.const_mul _).add (hf.const_mul _)) hh
  unfold kineticFlux
  linarith only [he,hx]

variable {b : Box} {ψ : Amp b.N} {W : FieldFn b.N} {M : Axis b.N → FieldFn b.N}
    {Q : Fin b.N → FieldFn b.N} {p : Wave}

def kineticBudget (b : Box) (ψ : Amp b.N) (p : Wave) :=
  16 * (energy b.side p ^ 2 * fourthKinetic b ψ) +
    4 * energy b.side p ^ 2 * (energy b.side p * kinetic b.side ψ) +
    2 * (energy b.side p ^ 2 * (2 * (hessianCost b ψ + fourthKinetic b ψ)))

theorem Ground.flux_sum (h : Ground b ψ) (ha : RealWave W ψ)
    (hm : ∀ i, RealWave (M i) (momentum b.side i ψ))
    (hq : ∀ j, RealWave (Q j)
      (longitudinal b.side j p (longitudinal b.side j p ψ))) :
    let U := blockDir b.side p M
    ∑ j, normSq (kineticFlux (energy b.side p) W (U j) (Q j)) ≤ kineticBudget b ψ p := by
  obtain ⟨hl,hc⟩ := h.parallel_fourth ha hm p
  have hf j := blockDir_real hm p j
  refine le_trans (sum_le_sum fun j _ ↦ kineticFlux_bound (hf j).lp (hq j).lp (hl j) _) ?_
  simp only [sum_add_distrib,← mul_sum,(hf _).mass_eq,(hq _).mass_eq]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (parallel_second h.eigen.regular p)
    (by norm_num)) (mul_le_mul_of_nonneg_left (h.1.parallel_sum p) (by positivity)))
    (mul_le_mul_of_nonneg_left hc zero_le_two)

end CoulombBEC
