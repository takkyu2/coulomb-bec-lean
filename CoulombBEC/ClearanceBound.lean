module

public import CoulombBEC.ContactRows

/-!
# From the kept rows to the full price of a single path layout
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

def clearCap (D T L r a f : ℝ) :=
  lineCost D T * r + ambientCost T L * a + 2*degreeCost T L * f

theorem clearCap_mono (hd : 1 ≤ D) (ht : 0 < T) (hl : 0 ≤ L)
    {r a f r' a' f' : ℝ} (hr : r ≤ r') (ha : a ≤ a') (hf : f ≤ f') :
    clearCap D T L r a f ≤ clearCap D T L r' a' f' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hr (lineCost_pos hd ht).le)
    (mul_le_mul_of_nonneg_left ha (ambientCost_pos ht hl).le))
    (mul_le_mul_of_nonneg_left hf (mul_nonneg zero_le_two (degreeCost_nn _ hl)))

theorem AmbientRows.clear {V : Finset (Fin b.N)} (h : j.AmbientRows I o u L)
    (hl : 1 < b.side/2) (ht : 1 ≤ T) (hc : ∀ i, 0 ≤ C i)
    (hs : S ⊆ U) (hu : U ⊆ I) (hn : j.Neighbors I o S U T)
    (hv : V ⊆ S) (ha : s ∪ t ⊆ I)
    (hb : (∑ i ∈ s, ∑ k ∈ t, j.toll T C o u i k) ≤ lineCost D T * P.score Q) :
    j.clearance T C s t V o u ≤
      clearCap D T L (P.score Q) S.card (∑ k ∈ U, C k) / b.density := by
  let A := j.toll T C o u
  have nn (i k) : 0 ≤ A i k := toll_nonneg hl ht hc _ _
  have hne (i k) : A i k = A k i := j.toll_flip ..
  have hh (J : Fin b.N → Finset (Fin b.N)) (he : ∀ i, J i ⊆ I) :
      (∑ i ∈ V, ∑ k ∈ J i, A i k) ≤ (∑ i ∈ S, ∑ k ∈ I, A i k) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hv
      fun i _ _ ↦ sum_nonneg fun k _ ↦ nn i k)
    exact sum_le_sum fun i _ ↦ sum_le_sum_of_subset_of_nonneg (he i) fun k _ _ ↦ nn i k
  have hr := h.charged (zero_lt_one.trans_le ht) hc hs hu hn
  have hi := (hh (fun i ↦ V.erase i) fun i ↦
    (erase_subset i V).trans (hv.trans (hs.trans hu))).trans hr
  have he := (hh (fun _ ↦ s ∪ t) fun _ ↦ ha).trans hr
  have hj : (∑ i ∈ s ∪ t, ∑ k ∈ V, A i k) ≤
      ambientCost T L * S.card + 2*degreeCost T L * ∑ k ∈ U, C k := by
    rw [sum_comm]
    exact le_trans (sum_le_sum (fun i _ ↦ sum_le_sum fun k _ ↦ (hne k i).le)) he
  have hp : 0 ≤ ∑ i ∈ s, ∑ k ∈ t, A i k := sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ nn i k
  have hq : 0 ≤ ∑ i ∈ s ∪ t, ∑ k ∈ V, A i k :=
    sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ nn i k
  have hd := b.density_pos
  unfold clearance crossToll internalToll doubleLayer clearCap
  field_simp
  unfold A at hi hj hp hq
  linarith only [hb,hi,hj,hp,hq]

end PathGrid

end CoulombBEC
