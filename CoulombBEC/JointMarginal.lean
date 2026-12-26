module

public import CoulombBEC.MarginalStep

/-!
# A uniform bound on the density of any fixed number of tagged charges
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {ι : Type} {b : Box} {ψ : Amp b.N} {I : Finset (Fin b.N)} {k : Fin b.N}
    {s : Finset ι} {u : ι → Config b.N} {C : ℝ}

theorem Ground.crude_cap (h : Ground b ψ) (s : Finset ι) (u : ι → Config b.N) :
    ProbeCap ψ s u s.card := by
  intro c
  have hx := h.1.probe s u c
  let v (i) := c i • move (u i) ψ
  have hv (i) : Domain b.side (v i) := (h.1.move _).scalar _
  have hk := (summable_sum (s := s) (fun i _ ↦ (hv i).1)).mul_left (s.card:ℝ)
  have he (i) : c i ^ 2 = ∑' x, v i x ^ 2 := by
    change _ = mass (v i)
    rw [show v i = c i • move (u i) ψ from rfl,mass_scale,move_mass,h.2.2.1,mul_one]
  rw [mass,sum_congr rfl (fun i (_ : i ∈ s) ↦ he i),
    ← Summable.tsum_finsetSum (fun i _ ↦ (hv i).1),← tsum_mul_left]
  refine hx.1.tsum_le_tsum ?_ hk
  intro x
  change (∑ i ∈ s, v i) x ^ 2 ≤ _
  simp only [Finset.sum_apply]
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ : ι ↦ (1:ℝ)) (fun i ↦ v i x)

theorem Ground.lift_cap (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hk : k ∉ I) (hc : DensityCap ψ I C) (hC : 0 ≤ C) :
    DensityCap ψ (insert k I) (densityFactor (I.card+1) * C) := by
  intro ι s u hi hu c
  let K := densityFactor (I.card+1) * C
  have hk' : 0 ≤ K := mul_nonneg (factor_nn _) hC
  have ha (n : ℕ) : ProbeCap ψ s u (K + (1/2:ℝ)^n * s.card) := by
    induction n with
    | zero =>
      intro c
      rw [pow_zero,one_mul]
      exact (h.crude_cap s u c).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hk') (sum_nonneg fun _ _ ↦ sq_nonneg _))
    | succ n ih =>
      rw [show K + (1/2:ℝ)^(n+1) * s.card = (K + (1/2:ℝ)^n * s.card + K)/2 by ring]
      exact h.improve_trace hl hd hk hc hC hi hu ih (by positivity)
  have ht : Tendsto (fun n : ℕ ↦ K + (1/2:ℝ)^n * s.card) atTop (𝓝 K) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_const (s.card:ℝ)).const_add K
  exact ge_of_tendsto' (ht.mul_const (∑ i ∈ s, c i ^ 2)) (fun n ↦ ha n c)

def marginalConstant : ℕ → ℝ
  | 0 => 1
  | n+1 => densityFactor (n+1) * marginalConstant n

theorem marginalConstant_nn (n : ℕ) : 0 ≤ marginalConstant n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (factor_nn _) ih

theorem Ground.joint_marginal (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (I : Finset (Fin b.N)) : DensityCap ψ I (marginalConstant I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    intro ι s u hi hu c
    have he (i) (hi : i ∈ s) : u i = 0 := funext fun j ↦ hu i hi j (notMem_empty _)
    have hs : s.card ≤ 1 := card_le_one.mpr fun i hi' j hj ↦ hi hi' hj
      ((he i hi').trans (he j hj).symm)
    rw [card_empty,marginalConstant]
    exact (h.crude_cap s u c).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
      (sum_nonneg fun _ _ ↦ sq_nonneg _))
  | @insert k I hk ih =>
    rw [card_insert_of_notMem hk,marginalConstant]
    exact h.lift_cap hl hd hk ih (marginalConstant_nn _)

end CoulombBEC
