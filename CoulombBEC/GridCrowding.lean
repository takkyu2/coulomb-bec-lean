module

public import CoulombBEC.GridForm
public import CoulombBEC.SmallBall

/-!
# Joint upper count tail for every subfamily of the cubical grid
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {b : Box} {ψ : Amp b.N} {F : FieldFn b.N}

def gridHits (ℓ : ℝ) (s : Finset (CubeIndex (gridSize ℓ))) (X : Torus N) :=
  ∑ j ∈ s, ballCount ℓ (gridCenter j) X

theorem grid_hits_bound (hl : 1 ≤ ℓ) (s : Finset (CubeIndex (gridSize ℓ))) (X : Torus N) :
    gridUnit^2 * gridHits ℓ s X ≤ 4 * gridCount ℓ s X := by
  unfold gridHits ballCount gridCount softCount
  rw [sum_comm,mul_sum,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  change _ ≤ 4 * ‖gridAmp ℓ gridUnit s gridCenter i X‖^2
  rw [grid_norm _ gridUnit_pos.le,mul_pow,mul_left_comm (4:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let v := fun j : CubeIndex (gridSize ℓ) ↦ pairAmp ℓ i X (gridCenter j)
  have hn : ∀ j, 0 ≤ v j := fun j ↦ pairAmp_nn _ _ _ _
  rw [sq, sum_mul,mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have hv := mul_le_mul_of_nonneg_left (single_le_sum (fun k _ ↦ hn k) hj) (hn j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4))
  by_cases h : site X i - gridCenter j ∈ smallBall ℓ
  · rw [Set.indicator_of_mem h]
    have hu : site (X - place i (gridCenter j)) i ∈ smallBall ℓ := by
      change site X i - site (place i (gridCenter j)) i ∈ smallBall ℓ
      rwa [site_place]
    have hp : 1/2 ≤ v j := (local_charge_detect hl i _ hu).trans
      (le_add_of_nonneg_right (norm_nonneg _))
    change 1 ≤ 4 * (v j * v j)
    nlinarith
  · rw [Set.indicator_of_notMem h]
    exact mul_nonneg (by norm_num) (mul_nonneg (hn _) (hn _))

def gridThreshold := 32 * cellThreshold / gridUnit^2

theorem gridThreshold_pos : 0 < gridThreshold :=
  div_pos (mul_pos (by norm_num) threshold_pos) (pow_pos gridUnit_pos _)

theorem Ground.grid_tail (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (s : Finset (CubeIndex (gridSize b.side))) (n : ℕ) :
    (∫ X in {X | gridThreshold * (b.density * (s.card+1 : ℝ) + n + 1) ≤
        gridHits b.side s X}, ‖F X‖^2) ≤ (1/2:ℝ)^(2*n+4) := by
  refine h.soft_tail (grid_scale_large hd s.card) hF
    (fun i X ↦ (grid_amp_le hl s i X).trans (by norm_num)) (grid_grad hl gridUnit_pos.le s
      gridCenter) (fun hu ↦ h.grid_form hl hd hF s hu) n ?_ ?_
  · exact measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ fun j _ ↦ ball_count_meas _ (gridCenter j))
  intro X hx
  have he := (mul_le_mul_of_nonneg_left (show gridThreshold *
    (b.density * (s.card+1 : ℝ) + n + 1) ≤ gridHits b.side s X from hx)
    (sq_nonneg gridUnit)).trans (grid_hits_bound hl s X)
  change 2 * momentLevel (gridScale b.density s.card) n ≤ gridCount b.side s X
  have hh : gridUnit^2 * gridThreshold = 32 * cellThreshold := by
    have := gridUnit_pos
    unfold gridThreshold
    field_simp
  rw [← mul_assoc,hh] at he
  unfold momentLevel gridScale
  linear_combination he / 4 + 6 * mul_nonneg threshold_pos.le
    (add_nonneg (Nat.cast_nonneg (α := ℝ) n) zero_le_one)

end CoulombBEC
