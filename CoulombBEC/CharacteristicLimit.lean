module

public import CoulombBEC.EventualUpper

/-!
# High density convergence against bounded one-body displacements, uniform in the volume
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace CoulombBEC

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {ψ : (i : ι) → Amp (B i).N}
    {d A : ι → ℝ}

theorem kinetic_cost_limit (hd : Tendsto d l atTop) (hA : Tendsto A l (𝓝 0))
    (P R δ η L : ℝ) :
    Tendsto (fun i ↦ kineticCost P R (d i) (A i) δ η L) l
      (𝓝 (kineticCost P R 0 0 δ η L)) := by
  have ht : Tendsto (fun i ↦ tailRate P R (d i) (A i)) l (𝓝 (tailRate P R 0 0)) := by
    have hs := ((hA.add (((tendsto_const_nhds (x := 3*staticConstant)).div_atTop hd).const_mul
      (modeBudget P))).const_mul ((1+P^2)^2)).const_mul (8*R)
    simpa only [tailRate,diffLoad,div_zero] using
      ((((tendsto_const_nhds (x := taggedCost P)).div_atTop hd).add_const
        (9 * fieldDirichlet P / (2*R))).add hs)
  have hk := (tendsto_const_nhds (x := diagonalBound P ^ 2)).div_atTop hd
  have hm := ((((ht.add (((ht.add ht).add hk).const_mul 81)).const_mul
    (2*(1+1/δ))).add hk).const_mul 2).const_mul 6
  simpa only [kineticCost,modulationRate,movingRate,shiftedRate,div_zero] using
    (((((hm.const_add (2 * ((shellConstant + 5/2) / P^3) +
      12*δ * (L * (staticConstant / 4)))).div_const η).const_add
        (η * (staticConstant / 4))).add ((hA.const_mul (P^2)).add_const
          (2 * shellConstant / P^3))))

def phaseLimit (P δ η L : ℝ) :=
  η * (staticConstant / 4) +
    (2 * ((shellConstant + 5/2) / P^3) + 12*δ * (L * (staticConstant / 4))) / η +
    2 * shellConstant / P^3

theorem phase_limit (P δ η L : ℝ) :
    Tendsto (fun R ↦ kineticCost P R 0 0 δ η L) atTop (𝓝 (phaseLimit P δ η L)) := by
  have ht : Tendsto (fun R ↦ tailRate P R 0 0) atTop (𝓝 0) := by
    simp only [tailRate,diffLoad,div_zero,mul_zero,add_zero,zero_add]
    exact tendsto_const_nhds.div_atTop
      (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  have hh := ((ht.add ((ht.add ht).const_mul 81)).const_mul (2*(1+1/δ))).const_mul 2
  simpa only [kineticCost,phaseLimit,modulationRate,movingRate,shiftedRate,
    div_zero,mul_zero,add_zero,zero_add] using
    (((((hh.const_mul 6).const_add (2 * ((shellConstant + 5/2) / P^3) +
      12*δ * (L * (staticConstant / 4)))).div_const η).const_add
        (η * (staticConstant / 4))).add_const (2 * shellConstant / P^3))

theorem phase_cut (η L : ℝ) :
    Tendsto (fun P ↦ phaseLimit P (1/P) η L) atTop (𝓝 (η * (staticConstant / 4))) := by
  have ht := tendsto_pow_atTop (α := ℝ) (n := 3) (by decide)
  have hδ : Tendsto (fun P : ℝ ↦ 1/P) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hh := ((tendsto_const_nhds (x := shellConstant + 5/2)).div_atTop ht).const_mul 2
  simpa only [phaseLimit,mul_zero,zero_mul,add_zero,zero_div] using
    ((((hh.add ((hδ.const_mul 12).mul_const (L * (staticConstant/4)))).div_const η).const_add
      (η * (staticConstant / 4))).add
        ((tendsto_const_nhds (x := 2*shellConstant)).div_atTop ht))

theorem characteristic_limit (h : ∀ i, Ground (B i) (ψ i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    {r : ι → Site} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ᶠ i in l, ChordBound (B i).side (r i) L) :
    Tendsto (fun i ↦ (kineticCos (B i).side (ψ i) (r i) -
      referenceCos (B i).side (r i)) / (B i).volume) l (𝓝 0) := by
  have hz : Tendsto (fun i ↦ 2 * (kineticCos (B i).side (ψ i) (r i) -
      referenceCos (B i).side (r i)) / (B i).volume) l (𝓝 0) := by
    have hu : Tendsto (fun n ↦ dyadic n * (staticConstant / 4)) atTop (𝓝 0) := by
      simpa using dyadic_limit.mul_const (staticConstant / 4)
    apply UpperAt.zero
    refine UpperAt.limit hu (Eventually.of_forall fun n ↦ ?_)
    refine UpperAt.limit (phase_cut (dyadic n) L) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with P hP
    refine UpperAt.limit (phase_limit P (1/P) (dyadic n) L) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    refine UpperAt.bound (kinetic_cost_limit hd (charge_error_tendsto h hl hd)
      P R (1/P) (dyadic n) L) ?_
    filter_upwards [hl,hd.eventually (eventually_ge_atTop (driftScale P^4)),hc]
      with i hi hj hk
    exact (h i).kinetic_character_bound hi hP hj hR
      (one_div_pos.mpr (zero_lt_one.trans_le hP)) (dyadic_pos n) hL hk
  rw [← zero_div (2:ℝ)]
  refine (hz.div_const 2).congr' (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  ring

end CoulombBEC
