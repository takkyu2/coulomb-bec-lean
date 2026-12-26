module

public import CoulombBEC.InfluenceColumn
public import CoulombBEC.CrowdedRow

/-!
# A nearby spectator forces one orientation of a different pair to fail
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ : ℝ} {i j k : Fin N} {X : Torus N}
variable {δ : ℝ} {s : Finset (Fin N × Fin N)} {e f : Fin N × Fin N}

theorem ball_at (hr : 0 < sep ℓ i j X) (hs : sep ℓ i j X ≤ δ) :
    ballKernel ℓ δ 0 (relativeSite i j X) = (sep ℓ i j X^2)⁻¹ := by
  rw [ballKernel,ballPower,← sep,Set.indicator_of_mem
    (show sep ℓ i j X ∈ Set.Ioc 0 δ from ⟨hr,hs⟩),pow_zero,one_div]

namespace Isolated
variable (h : Isolated ℓ σ i j X)
include h

theorem third_contact (hk : k ∈ spectators i j) (hs : sep ℓ i k X ≤ ℓ/8) :
    1/2 ≤ isolation ℓ 0 i k X := by
  have he := h.distant hk
  have hp := h.hl
  have hv := h.pos
  have hu := h.upper
  have hx : safeSq ℓ 0 i j X = sep ℓ i j X^2 := by
    simp only [safeSq,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero,flatSq]
    exact flat_inside hp (by positivity) (by linarith)
  have hm : j ∈ spectators i k := mem_spectators.mpr ⟨(mem_spectators.mp hk).1.symm,h.ne.symm⟩
  have hh := single_le_sum (f := fun t ↦ repel ℓ 0 i t X) (fun t _ ↦ by unfold repel; positivity) hm
  rw [isolation_value hp hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity))
    (by norm_num))
  rw [repel,hx]
  field_simp
  nlinarith [pow_le_pow_left₀ hv.le (h.nearest (mem_spectators.mp hk).2) 4,
    show 0 ≤ sep ℓ i j X ^ 4 by positivity]

theorem reach_decay (hk : k ≠ i) :
    influence ℓ X (i,j) k / sep ℓ i j X^2 ≤ (sep ℓ i k X^2)⁻¹ ∧
    influence ℓ X (i,j) k / sep ℓ i j X^2 ≤ sep ℓ i j X^2 * (sep ℓ i k X^4)⁻¹ := by
  have he := h.nearest hk
  have hp := h.pos
  have hu := hp.trans_le he
  simp only [influence,reach,ite_eq_right hk]
  constructor
  · field_simp
    exact pow_le_pow_left₀ hp.le he 3
  field_simp
  exact he

theorem influence_far (hk : k ≠ i) (hd : sep ℓ i j X ≤ δ) (hs : δ < sep ℓ k i X) :
    influence ℓ X (i,j) k / sep ℓ i j X^2 ≤ δ^2 * fourthTail ℓ δ (relativeSite k i X) := by
  have ht := (h.reach_decay hk).2
  rw [sep_swap ℓ k i X] at ht
  exact ht.trans (mul_le_mul (pow_le_pow_left₀ h.pos.le hd 2)
    (fourthTail_dom h.hl (h.pos.trans_le hd) hs) (by positivity) (sq_nonneg _))

theorem influence_spill (hk : k ∈ spectators i j) (hd : sep ℓ i j X ≤ δ) (hδ : δ ≤ ℓ/8) :
    influence ℓ X (i,j) k / sep ℓ i j X^2 ≤
      spill ℓ δ k i X + δ^2 * fourthTail ℓ δ (relativeSite k i X) := by
  have hn := (mem_spectators.mp hk).2
  by_cases hs : sep ℓ k i X ≤ δ
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (fourthTail_nn _ _ _))
    rw [sep_swap ℓ i k X] at hs
    refine le_add_of_nonneg_of_le (gatedForce_bounds _ _ _ _ _).1 ?_
    rw [gatedForce,ite_eq_left (h.third_contact hk (hs.trans hδ)),
      ball_at (h.pos.trans_le (h.nearest hn)) hs]
    exact (h.reach_decay hn).1
  exact le_add_of_nonneg_of_le (spill_bounds _ _ _ _ _).1 (h.influence_far hn hd (lt_of_not_ge hs))

end Isolated

end CoulombBEC
