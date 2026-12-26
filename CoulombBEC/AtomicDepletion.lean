module

public import CoulombBEC.AllBoxDepletion

/-!
# The physical density parameter and the depletion as the Wigner-Seitz radius tends to zero
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

open Real

theorem atomic_depletion {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} {ρ rs k : ι → ℝ}
    (h : ∀ i, ComplexGround (B i) (f i)) (hl : Tendsto (fun i ↦ (B i).side) l atTop)
    (hk : ∀ i, 0 < k i) (hr : ∀ i, 0 < rs i) (hs : Tendsto rs l (𝓝 0))
    (hu : ∀ i, (B i).density = k i / (16 * π))
    (hp : ∀ i, k i ^ 4 = 16 * π * ρ i) (hv : ∀ i, 4 * π * ρ i * rs i ^ 3 = 3) :
    Tendsto (fun i ↦ (1 - complexQ (f i)) / (rs i) ^ (3/4 : ℝ)) l
      (𝓝 (atomicScale * depletionConstant)) := by
  have he (i : ι) : (B i).density⁻¹ = atomicScale * (rs i) ^ (3/4 : ℝ) := by
    apply mul_left_cancel₀ depletionConstant_pos.ne'
    rw [← div_eq_mul_inv,atomic_conversion (hk i) (hr i) (hu i) (hp i) (hv i)]
    ring
  have ht : Tendsto (fun i ↦ (B i).density⁻¹) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Eventually.of_forall fun i ↦ Set.mem_Ioi.mpr (inv_pos.mpr (B i).density_pos)⟩
    simp_rw [he]
    have hw := hs.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 3/4))
    simpa [Real.zero_rpow (by norm_num : (3/4:ℝ) ≠ 0)] using hw.const_mul atomicScale
  have hd : Tendsto (fun i ↦ (B i).density) l atTop := by
    simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp ht
  refine ((depletion_coefficient h hl hd).const_mul atomicScale).congr' (Eventually.of_forall fun i ↦ ?_)
  have hs' := Real.rpow_pos_of_pos (hr i) (3/4:ℝ)
  rw [eq_div_iff hs'.ne']
  calc
    _ = (atomicScale * (rs i) ^ (3/4:ℝ)) * (B i).density * (1 - complexQ (f i)) := by ring
    _ = _ := by rw [← he,inv_mul_cancel₀ (B i).density_pos.ne',one_mul]

end CoulombBEC
