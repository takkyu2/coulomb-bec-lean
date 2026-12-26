module

public import CoulombBEC.InverseWeights

/-!
# A dimension-independent cutoff for an isolated ordered pair
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}

def spectators (i j : Fin N) := (univ.erase i).erase j

@[simp] theorem mem_spectators : k ∈ spectators i j ↔ k ≠ j ∧ k ≠ i := by
  simp [spectators]

def surround (ℓ σ : ℝ) (i j : Fin N) := ∑ k ∈ spectators i j, repel ℓ σ i k

def isolation (ℓ σ : ℝ) (i j : Fin N) :=
  (100000000:ℝ) • ((flatSq ℓ i j * flatSq ℓ i j) * surround ℓ σ i j)

def gate (ℓ σ : ℝ) (i j : Fin N) := (unitCore : ℝ → ℝ) ∘ isolation ℓ σ i j

theorem surround_smooth (hl : 0 < ℓ) (hs : 0 < σ) (i j : Fin N) :
    BoxSmooth ℓ (surround ℓ σ i j) :=
  BoxSmooth.sum fun k _ ↦ repel_smooth hl hs i k

theorem isolation_smooth (hl : 0 < ℓ) (hs : 0 < σ) (i j : Fin N) :
    BoxSmooth ℓ (isolation ℓ σ i j) :=
  (((flatSq_smooth hl i j).mul (flatSq_smooth hl i j)).mul (surround_smooth hl hs i j)).scale _

theorem gate_smooth (hl : 0 < ℓ) (hs : 0 < σ) (i j : Fin N) :
    BoxSmooth ℓ (gate ℓ σ i j) :=
  (isolation_smooth hl hs i j).compose unitCore.contDiff

theorem isolation_value (hl : 0 < ℓ) (hr : sep ℓ i j X ≤ ℓ/8) (σ : ℝ) :
    isolation ℓ σ i j X =
      100000000 * (sep ℓ i j X^4 * ∑ k ∈ spectators i j, repel ℓ σ i k X) := by
  have he := flat_inside (i := i) (j := j) (X := X) hl
    (by positivity : 0 < ℓ/4) (by linarith)
  rw [isolation,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.mul_apply,flatSq,he,surround,Finset.sum_apply]
  ring

theorem gate_on (hl : 0 < ℓ) (hs : 0 < σ) (hx : isolation ℓ σ i j X < 1/2) :
    gate ℓ σ i j =ᶠ[𝓝 X] fun _ ↦ 1 := by
  have hc := (isolation_smooth hl hs i j).cont hl
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with Y hy
  have hn : 0 ≤ isolation ℓ σ i j Y := by
    simp only [isolation,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,surround,Finset.sum_apply,repel,
      ← sq]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _))
  apply unitCore.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,Real.norm_of_nonneg hn]
  exact le_of_lt hy

theorem gate_off (hl : 0 < ℓ) (hs : 0 < σ) (hx : 1 < isolation ℓ σ i j X) :
    gate ℓ σ i j =ᶠ[𝓝 X] 0 := by
  have hc := (isolation_smooth hl hs i j).cont hl
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx)] with Y hy
  apply unitCore.zero_of_le_dist
  rw [dist_zero_right,Real.norm_eq_abs]
  exact le_trans (le_of_lt hy) (le_abs_self _)

structure Isolated (ℓ σ : ℝ) (i j : Fin N) (X : Torus N) : Prop where
  hl : 0 < ℓ
  hs : 0 < σ
  ne : i ≠ j
  lower : σ ≤ sep ℓ i j X
  upper : sep ℓ i j X ≤ ℓ/8
  active : isolation ℓ σ i j X ≤ 1

end CoulombBEC
