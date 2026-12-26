module

public import CoulombBEC.CrowdedTriple

/-!
# Summing the two orientations before squaring, with no box-volume loss
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {δ : ℝ} {i j k : Fin b.N}

def spill {N : ℕ} (ℓ δ : ℝ) (i j : Fin N) (X : Torus N) :=
  gatedForce ℓ δ i j X + gatedForce ℓ δ j i X

theorem spill_meas (δ : ℝ) (i j : Fin b.N) : Measurable (spill b.side δ i j) :=
  (gatedForce_meas b.side_pos _ _ _).add (gatedForce_meas b.side_pos _ _ _)

theorem spill_bounds {N : ℕ} (ℓ δ : ℝ) (i j : Fin N) (X : Torus N) :
    0 ≤ spill ℓ δ i j X ∧ spill ℓ δ i j X ≤ 2 * ballKernel ℓ δ 0 (relativeSite i j X) := by
  have hi := gatedForce_bounds ℓ δ i j X
  have hj := gatedForce_bounds ℓ δ j i X
  unfold ballKernel at hj ⊢
  rw [← sep,sep_swap ℓ i j X] at hj
  exact ⟨add_nonneg hi.1 hj.1,(add_le_add hi.2 hj.2).trans_eq (two_mul _).symm⟩

def spillRow (b : Box) (δ : ℝ) (i : Fin b.N) (X : Torus b.N) :=
  ∑ j ∈ univ.erase i, spill b.side δ i j X

theorem Ground.spill_row (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hδ : 0 < δ) (hs : δ ≤ b.side/8) (i : Fin b.N) :
    IntBudget (positionLaw F) (fun X ↦ spillRow b δ i X ^ 2)
      (b.N * (4 * (crowdCoeff * (b.N * thirdCost b.side δ)) + b.N * (4 * thirdCost b.side δ))) := by
  let A := crowdCoeff * (b.N * thirdCost b.side δ)
  let B := thirdCost b.side δ
  have ha : 0 ≤ A := mul_nonneg (by unfold crowdCoeff; norm_num)
    (mul_nonneg b.num_pos.le (thirdCost_nn _ _))
  have hb : 0 ≤ B := thirdCost_nn _ _
  have hi (j : Fin b.N) (hj : j ∈ univ.erase i) :
      IntBudget (positionLaw F) (fun X ↦ spill b.side δ i j X ^ 2) (4*A) := by
    have hij := (mem_erase.mp hj).1
    have he := ((h.gated_diagonal hl hd hF hδ hs hij.symm).add
      (h.gated_diagonal hl hd hF hδ hs hij)).scale (c := 2) zero_le_two
    refine (he.weaken (le_of_eq (show 2 * (A+A) = 4*A by ring))).mono
      ((spill_meas δ i j).pow_const 2) (fun _ ↦ sq_nonneg _) (fun X ↦ ?_)
    unfold spill
    nlinarith [sq_nonneg (gatedForce b.side δ i j X - gatedForce b.side δ j i X)]
  have ho (j : Fin b.N) (hj : j ∈ univ.erase i) (k : Fin b.N) (hk : k ∈ univ.erase i)
      (hn : j ≠ k) :
      IntBudget (positionLaw F) (fun X ↦ spill b.side δ i j X * spill b.side δ i k X) (4*B) := by
    have he := h.near_triple hl hd hF hδ hs (mem_erase.mp hj).1.symm
      (mem_erase.mp hk).1.symm hn (ballKernel_nn _ _ _) (small_ball_cost b.side_pos hδ hs)
    refine (he.scale (show (0:ℝ) ≤ 4 by norm_num)).mono
      ((spill_meas δ i j).mul (spill_meas δ i k))
      (fun X ↦ mul_nonneg (spill_bounds _ _ _ _ X).1 (spill_bounds _ _ _ _ X).1) (fun X ↦ ?_)
    exact (mul_le_mul (spill_bounds b.side δ i j X).2 (spill_bounds b.side δ i k X).2
      (spill_bounds _ _ _ _ _).1 (mul_nonneg zero_le_two (ballKernel_nn _ _ _ _))).trans_eq
        (by ring)
  have hc : ((univ.erase i).card:ℝ) ≤ b.N := by
    exact_mod_cast (card_le_univ (univ.erase i)).trans (le_of_eq (Fintype.card_fin _))
  have hp : IntBudget (positionLaw F) (fun X ↦ spillRow b δ i X ^ 2)
      ((univ.erase i).card * (4*A + (univ.erase i).card * (4*B))) :=
    square_cap_sum (s := univ.erase i) (f := fun j ↦ spill b.side δ i j)
      (by positivity : 0 ≤ 4*B) hi ho
  exact hp.weaken (mul_le_mul hc
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*B)))
    (by positivity) b.num_pos.le)

def spillCost := (4*crowdCoeff+4) * marginalConstant 3 * (8*π+64)^2

def spillPower (b : Box) (δ : ℝ) (X : Torus b.N) :=
  ∑ i, (spillRow b δ i X / b.density)^2

theorem Ground.spill_control (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hδ : 0 < δ) (hs : δ ≤ b.side/8) :
    IntBudget (positionLaw F) (spillPower b δ) (b.N * spillCost * δ^2) := by
  have hh := IntBudget.repeated (s := univ)
    (fun i _ ↦ (h.spill_row hl hd hF hδ hs i).divide (sq_nonneg b.density))
  simp only [card_univ,Fintype.card_fin,← div_pow] at hh
  apply hh.weaken
  have hp := b.side_pos
  have hn := b.num_pos
  unfold spillCost thirdCost Box.density Box.volume
  exact le_of_eq (by field_simp)

end CoulombBEC
