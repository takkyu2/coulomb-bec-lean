module

public import CoulombBEC.ComplexState

/-!
# A direct condensation limit with an explicit volume restriction
-/

@[expose] public section
noncomputable section
open Real Filter Topology

namespace CoulombBEC

variable {b : Box}

theorem coarse_side (b : Box) (h : 1 ≤ b.side) :
    shellConstant + rowConstant b.side ≤ (1 + 3 * shellConstant) * b.side ^ 3 := by
  have hc := shellConstant_pos.le
  rw [rowConstant]
  nlinarith [one_le_pow₀ h (n := 3), mul_le_mul_of_nonneg_left (one_le_pow₀ h (n := 3)) hc]

theorem coarse_rate {M : ℝ} {ψ : State b.N} (h : ComplexGround b ψ)
    (hside : 1 ≤ b.side) (hM : 1 + 3 * shellConstant ≤ M) (hd : M ^ 3 ≤ b.density / b.side ^ 15) :
    1 - complexQ ψ ≤ (1 + 3 * shellConstant) / (M * (2 * π) ^ 2) := by
  have hp : 0 < M := by linarith [shellConstant_pos]
  have hl := b.side_pos
  let K := M * b.side ^ 5
  have hK : rowConstant b.side ≤ K :=
    (le_add_of_nonneg_left shellConstant_pos.le).trans ((coarse_side b hside).trans
      (mul_le_mul hM (pow_le_pow_right₀ hside (show 3 ≤ 5 by decide)) (by positivity) hp.le))
  have hk : K ^ 3 ≤ b.density := by
    convert (le_div_iff₀ (by positivity : 0 < b.side ^ 15)).mp hd using 1
    unfold K
    ring
  refine (complex_preliminary_rate h hK hk).trans ?_
  refine (div_le_div_of_nonneg_right (coarse_side b hside)
    (mul_nonneg (by unfold K; positivity) (sq_nonneg (mesh b.side)))).trans_eq ?_
  unfold K mesh
  field_simp

/-- The elementary estimate applies when d/ℓ¹⁵ → ∞, including all fixed
boxes. The condition is retained explicitly. -/
theorem growing_bec {ι : Type*} {l : Filter ι} {B : ι → Box}
    {ψ : (i : ι) → State (B i).N} (h : ∀ i, ComplexGround (B i) (ψ i))
    (hs : ∀ i, 1 ≤ (B i).side)
    (hd : Tendsto (fun i ↦ (B i).density / (B i).side ^ 15) l atTop) :
    Tendsto (fun i ↦ complexQ (ψ i)) l (𝓝 1) := by
  have hp : 0 < (2 * π) ^ 2 := by positivity
  have ht := (tendsto_const_nhds (x := 1 + 3 * shellConstant)).div_atTop
    (tendsto_id.atTop_mul_const hp)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM, hm⟩ := ((eventually_ge_atTop (1 + 3 * shellConstant)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hd.eventually (eventually_ge_atTop (M ^ 3))] with i hi
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (complexQ_bounds (h i)).2)]
  exact lt_of_le_of_lt (coarse_rate (h i) (hs i) hM hi) hm

end CoulombBEC
