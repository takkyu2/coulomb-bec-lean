module

public import CoulombBEC.PairDifferentiation
public import CoulombBEC.TurnSupport

/-!
# Bounds for an entry of a first or second derivative with one marked label
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

theorem VectorWeights.second_entry {N : ℕ} {x : ScalePoint N} {V : VectorWave N}
    {u : Axis N → ℝ} (h : VectorWeights x V u) (a c k : Axis N) :
    ‖pD x.side k (pD x.side c (V a)) x.pos‖ ≤ u k := by
  have hm := h.margins
  refine (x.val_le 1 _).trans (le_trans ?_ (hm.right k))
  exact (single_le_sum (f := fun l ↦ dyadWeight x V a l k)
    (fun l _ ↦ hm.nn _ l k) (mem_univ c)).trans
    (single_le_sum (f := fun i ↦ ∑ l, dyadWeight x V i l k)
      (fun i _ ↦ sum_nonneg fun l _ ↦ hm.nn i l k) (mem_univ a))

theorem flow_zero_spectator (he : k ∈ spectators i j) (R ε : ℝ) (p : Wave) (a : Three) :
    closeFlow b R ε p (i,j) (k,a) = 0 := by
  simp [closeFlow,opposite,pairSign_zero he]

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem first_entry (he : e ∈ nearSet b.side (ε/2) R X) (a c : Axis b.N) :
    ‖pD b.side c (closeFlow b R ε p e a) X‖ ≤
      flowScale b p * influence b.side X e c.1 * sep b.side e.1 e.2 X := by
  have hu := (h.local_pairs.estimates X e he (nearSet_family _ _ _ _ _ he).1.pos).first_col c
  exact (single_le_sum (f := fun a ↦ ‖pD b.side c (closeFlow b R ε p e a) X‖)
    (fun a _ ↦ norm_nonneg _) (mem_univ a)).trans hu

theorem second_entry (hp : p ≠ 0) (hne : i ≠ j) (X : Torus b.N) (a c m : Axis b.N) :
    ‖pD b.side m (pD b.side c (closeFlow b R ε p (i,j) a)) X‖ ≤
      flowScale b p * influence b.side X (i,j) m.1 := by
  by_cases he : (i,j) ∈ nearSet b.side (ε/2) R X
  · exact (h.local_pairs.estimates X (i,j) he
      (nearSet_family _ _ _ _ _ he).1.pos).second_entry a c m
  have hv := h.flow_off X (i,j) (by simp [pairSet,hne]) he a
  rw [(pD_off (pD_off hv b.side c) b.side m).eq_of_nhds,Pi.zero_apply,norm_zero]
  exact mul_nonneg (flowScale_pos b hp).le (influence_nn b.side_pos _ _ _)

end SmallBand

end CoulombBEC
