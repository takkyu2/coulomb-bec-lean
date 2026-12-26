module

public import CoulombBEC.FaceBounds

/-!
# Two coordinates of slack allow either order of the reverse substitutions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Turn

variable {g : Gate} {u v : j.Vertex → ℝ} {z w : Site} {K : ℝ}
    {Y Z : j.Point} {p q : Move b.N j.Vertex}

def stableBin (j : PathGrid b τ) (g : Gate) (Y : j.Point) (z : Site) :=
  ((j.binAt Y g.radius z).card:ℝ) ≤ g.capacity*b.density

theorem Face.weight (h : j.Face g K z u) (Y : j.Point) :
    crowd u Y ≤ K * ((j.binAt Y g.radius z).card:ℝ) / b.density := by
  rw [crowd,expect_eq_sum_div_card,card_univ,Fintype.card_fin]
  apply (div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h.high (Y i))
    (Nat.cast_nonneg _)).trans_eq
  have hh (i) : K * j.coverWeight g z (Y i) =
      (K*b.volume) * reached b.side g.radius (meshSite (Y i)-z) := (mul_assoc ..).symm
  simp_rw [hh]
  rw [← bin_sum,sum_const,nsmul_eq_mul,Box.density]
  have := b.vol_pos
  have := b.num_pos
  field_simp

theorem Face.slack (h : j.Face g K z u) (hd : 1 ≤ b.density) (hk : 0 ≤ K)
    (hs : j.stableBin g Y z) {I : Finset (Fin b.N)}
    (hf : j.Frozen I Z Y) (hc : I.card ≤ 2) : crowd u Z ≤ buffer g K := by
  apply (h.weight Z).trans
  rw [div_le_iff₀ b.density_pos,buffer,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hf.capacity hc _ _).trans ?_) hk
  unfold stableBin at hs
  linarith only [hs,hd]

theorem Face.initial (h : j.Face g K z u) (hd : 1 ≤ b.density) (hk : 0 ≤ K)
    (hs : j.stableBin g Y z) : crowd u Y ≤ buffer g K :=
  h.slack hd hk hs (I:=∅) (fun _ _ ↦ rfl) (by simp)

theorem Face.next (h : j.Face g K z u) (hd : 1 ≤ b.density) (hk : 0 ≤ K)
    (hs : j.stableBin g Y z) (p : Move b.N j.Vertex) : crowd u (change Y p) ≤ buffer g K :=
  h.slack hd hk hs (I:={p.1}) (fun _ hi ↦ fixed (mt mem_singleton.mpr hi)) (by simp)

theorem Face.pair (h : j.Face g K z u) (hd : 1 ≤ b.density) (hk : 0 ≤ K)
    (hs : j.stableBin g Y z) (p q : Move b.N j.Vertex) :
    crowd u (change (change Y p) q) ≤ buffer g K := by
  refine h.slack hd hk hs (I:={p.1,q.1}) ?_ ((card_insert_le ..).trans (by simp))
  intro i hi
  simp only [mem_insert,mem_singleton,not_or] at hi
  exact (fixed hi.2).trans (fixed hi.1)

end PathGrid

end CoulombBEC
