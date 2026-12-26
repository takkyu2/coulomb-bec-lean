module

public import CoulombBEC.CommutatorFlux

/-!
# Uniform bound on the kinetic part of the commutator evaluated on form-domain tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G : FieldFn N}

theorem wavePair_phase_le (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) (u : Config N)
    {r : ℝ} (he : (r:ℂ) = wavePair (fun X ↦ character u X * F X) G) :
    r^2 ≤ normSq F * normSq G := by
  have hh : normSq (fun X ↦ character u X * F X) = normSq F := by
    simp only [normSq,norm_mul,character_norm,one_mul]
  rw [wavePair_eq (character_mul hf u) hg] at he
  rw [← hh,waveNorm_eq (character_mul hf u),waveNorm_eq hg,← mul_pow,← sq_abs r,
    ← Real.norm_eq_abs,← Complex.norm_real,he]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

theorem normSq_nn (F : FieldFn N) : 0 ≤ normSq F :=
  integral_nonneg fun _ ↦ sq_nonneg _

variable {b : Box} {ψ z : Amp b.N}

theorem kineticBracket_bound (h : Ground b ψ) (hz : Domain b.side z) (p : Wave) :
    kineticBracket b.side p ψ z ^ 2 ≤
      energy b.side p * shiftForm b.side (form b.side ψ) z z * kineticBudget b ψ p := by
  obtain ⟨A,ha⟩ := h.1.real_wave
  obtain ⟨B,hb⟩ := hz.real_wave
  obtain ⟨M,hm⟩ := h.1.momentum_fields
  obtain ⟨Y,hy⟩ := hz.momentum_fields
  choose Q hq using fun j ↦ ((h.eigen.regular.parallel j p).long_sq j p).represent
  let P := blockDir b.side p M
  let Z := blockDir b.side p Y
  let V j := relativeGrad A B (P j) (Z j)
  let K j := kineticFlux (energy b.side p) A (P j) (Q j)
  have hp j := blockDir_real hm p j
  have hr j := blockDir_real hy p j
  obtain ⟨hv,ht⟩ := h.parallel_relative hz ha hb hm hy p
  have hk := h.flux_sum ha hm hq
  have he j := (h.parallel_fourth ha hm p).1 j
  have hl j : MemLp (K j) 2 volume :=
    kineticFlux_lp _ (hp j).lp (hq j).lp (he j)
  unfold kineticBracket
  refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun j ↦ normSq (V j))
    (g := fun j ↦ normSq (K j)) (fun _ _ ↦ normSq_nn _) (fun _ _ ↦ normSq_nn _) ?_)
    (mul_le_mul ht hk (sum_nonneg fun _ _ ↦ normSq_nn _)
      (mul_nonneg (energy_nonneg _ _) (h.bottom.nonneg hz)))
  intro j _
  exact wavePair_phase_le (hv j) (hl j) _ (kineticBracket_term ha hb (hp j) (hq j)
    (hr j) (h.transverse ha (hp j)) (he j) (h.shifted_ratio hz ha hb hm hy p j))

end CoulombBEC
