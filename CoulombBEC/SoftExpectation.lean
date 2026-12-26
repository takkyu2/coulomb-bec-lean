module

public import CoulombBEC.SoftForm
public import CoulombBEC.TrialLower

/-!
# Comparison in the full labelled form via two real Fourier amplitudes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R K : ℝ} {b : Box} {U : Site → ℝ} {v : Wave → ℝ}
    {F : FieldFn N} {A : FieldFn b.N}

def fieldInteraction (v : Wave → ℝ) (F : FieldFn N) :=
  interaction v (realPart (fc F)) (realPart (fc F)) +
    interaction v (imagPart (fc F)) (imagPart (fc F))

theorem field_sum (h : FiniteEnergy ℓ F) (hl : 0 < ℓ) (hv : ∀ q, |v q| ≤ green ℓ q) :
    HasSum (fun q ↦ v q * structurePair F q / (4 * (N : ℝ))) (fieldInteraction v F) := by
  have hr := interaction_summable hl h.parts.1 h.parts.1 hv
  have hi := interaction_summable hl h.parts.2 h.parts.2 hv
  simp only [← h.pair_eq,mul_add,add_div,fieldInteraction,interaction]
  exact (hr.hasSum.div_const _).add (hi.hasSum.div_const _)

theorem SiteKernel.form_expect (hu : SiteKernel b U v) (hv : ∀ q, |v q| ≤ green b.side q) (hf : BoxSmooth b.side A) :
    CoulombBEC.expect A (pairPotential b U) = fieldInteraction v A := by
  have hc := hf.cont b.side_pos
  have ht (i : Fin b.N) (j) (hj : j ∈ univ.erase i) :=
    hu.pair_integrable (ne_of_mem_erase hj).symm hc
  have hs := hasSum_sum (s:=univ) fun i _ ↦ hasSum_sum (s:=univ.erase i) fun j hj ↦
    hu.pair_eval (ne_of_mem_erase hj).symm hc
  have hh : CoulombBEC.expect A (pairPotential b U) = (4*b.density)⁻¹ *
      ∑ i, ∑ j ∈ univ.erase i, ∫ X, U (relativeSite i j X) * ‖A X‖^2 := by
    simp only [CoulombBEC.expect,pairPotential,mul_assoc,sum_mul]
    rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (ht i))]
    simp_rw [fun i ↦ integral_finsetSum _ (ht i)]
  rw [hh]
  refine (hs.mul_left _).unique
    ((field_sum (hf.form_domain b.side_pos) b.side_pos hv).congr_fun fun q ↦ ?_)
  have he (i : Fin b.N) : (∑ j : Fin b.N, if i = j then (0:ℝ) else
      (fc (probabilityFn A) (transfer i j q)).re) =
      ∑ j ∈ univ.erase i, (fc (probabilityFn A) (transfer i j q)).re := by
    rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
    exact sum_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_erase hj).symm
  simp only [structurePair,he,← mul_sum,Box.density]
  have := b.vol_pos
  have := b.num_pos
  field_simp


theorem soft_expectation (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2)
    (hk : 0 < K) (ha : BoxSmooth b.side A) :
    |expect A (pairPotential b (greenKernel b.side 1)) -
      expect A (pairPotential b (cloudAt b.side R))| ≤
      smearError b.side_pos K R * (b.N * normSq A + ∫ X, dirDensity b.side A X) := by
  have hp := b.side_pos
  have hf := ha.form_domain hp
  rw [(green_kernel zero_lt_one hl).expect ha,
    (soft_kernel hl hr hs).form_expect (softSymbol_le hp hr hs) ha,
    ← ha.kin_eq hp,hf.kinetic_eq,hf.mass_eq,positionPotential,fieldInteraction,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add (smearing_bound hp hr hs hk b.num_pos hf.parts.1)
    (smearing_bound hp hr hs hk b.num_pos hf.parts.2)).trans_eq ?_)
  unfold cost complexMass
  ring

end CoulombBEC
