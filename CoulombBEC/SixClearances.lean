module

public import CoulombBEC.RoutedClearance

/-!
# The same bound applies to the two single arms and the joint arm on each side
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

variable {X : j.Pairing} {l : Fin b.N → ℕ}

namespace Pairing

namespace Routed

variable (h : X.Routed P Q l) (hl : 1 < b.side/2) (ht : 1 ≤ T)
    (hc : ∀ i, 0 ≤ C i)
include h hl ht hc

theorem left (he : o = X.base ∨ o = X.first.terminal) :
    j.clearance T C (X.two.labels \ X.one.labels)
      (X.one.labels \ X.strip P Q l (widthCut D T))
      (X.one.labels ∩ X.strip P Q l (widthCut D T)) o X.base ≤ X.localCap P Q l T C := by
  have hw : X.Allowed o := he.elim (fun e ↦ e.symm ▸ X.proposed) (fun e ↦ e.symm ▸ X.firstAllowed)
  refine h.clear hl ht hc hw inter_subset_right ?_ ?_
  · exact union_subset (sdiff_subset.trans subset_union_right) (sdiff_subset.trans subset_union_left)
  have ha (i) (_ : i ∈ X.one.labels \ X.strip P Q l (widthCut D T)) :
      o i = X.base i ∨ o i = X.first.terminal i := he.imp
    (fun e ↦ congrFun e i) (fun e ↦ congrFun e i)
  have hb (k) (hk : k ∈ X.two.labels \ X.one.labels) :
      o k = X.base k ∨ o k = X.second.terminal k := by
    apply Or.inl
    rcases he with rfl|rfl
    · rfl
    exact (X.unchanged (mem_sdiff.mp hk).2 X.a X.z).2.1
  rw [sum_comm]
  refine le_trans ?_ (h.cross (zero_lt_one.trans_le ht) C sdiff_subset sdiff_subset ha hb
    (fun _ hi _ _ ↦ Or.inl (mem_sdiff.mp hi).2))
  exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ (j.toll_flip ..).le

theorem right (he : o = X.base ∨ o = X.second.terminal) :
    j.clearance T C (X.one.labels \ X.two.labels)
      (X.two.labels \ X.strip P Q l (widthCut D T))
      (X.two.labels ∩ X.strip P Q l (widthCut D T)) o X.base ≤ X.localCap P Q l T C := by
  have hw : X.Allowed o :=
    he.elim (fun e ↦ e.symm ▸ X.proposed) (fun e ↦ e.symm ▸ X.secondAllowed)
  refine h.clear hl ht hc hw inter_subset_right ?_ ?_
  · exact union_subset (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right)
  refine h.cross (zero_lt_one.trans_le ht) C sdiff_subset sdiff_subset ?_ ?_
    (fun _ _ _ hk ↦ Or.inr (mem_sdiff.mp hk).2)
  · intro i hi
    apply Or.inl
    rcases he with rfl|rfl
    · rfl
    exact (X.unchanged (mem_sdiff.mp hi).2 X.c X.w).2.1
  exact fun k _ ↦ he.imp (fun e ↦ congrFun e k) (fun e ↦ congrFun e k)

theorem joint (he : o = X.base ∨ o = X.reverse.terminal) :
    j.clearance T C (X.one.labels \ X.strip P Q l (widthCut D T))
      (X.two.labels \ X.strip P Q l (widthCut D T)) (X.strip P Q l (widthCut D T))
      o X.base ≤ X.localCap P Q l T C := by
  have hw : X.Allowed o :=
    he.elim (fun e ↦ e.symm ▸ X.proposed) (fun e ↦ e.symm ▸ X.reverseAllowed)
  have hp := h.contacts (zero_lt_one.trans_le ht)
  have hx := X.exchange hp.subset hp.affected
  refine h.clear hl ht hc hw (Subset.rfl) ?_ ?_
  · exact union_subset (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right)
  exact h.cross (zero_lt_one.trans_le ht) C sdiff_subset sdiff_subset
    (fun i hi ↦ he.imp (fun e ↦ congrFun e i) (fun e ↦ (congrFun e i).trans (hx.kept₁ i hi).2.1.symm))
    (fun i hi ↦ he.imp (fun e ↦ congrFun e i) (fun e ↦ (congrFun e i).trans (hx.kept₂ i hi).2.1.symm))
    (fun _ hi _ _ ↦ Or.inl (mem_sdiff.mp hi).2)

end Routed

end Pairing

end PathGrid

end CoulombBEC
