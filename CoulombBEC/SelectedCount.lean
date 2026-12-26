module

public import CoulombBEC.LabelSquares

/-!
# Counting particles in selected separated regions with smooth walls
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant
variable {i j : Fin b.N} {X : Torus b.N}
variable {f : J → ℝ} {κ : ℝ}
variable {t : Finset Site} {p : Pricing}

def localWall (b : Box) (R : ℝ) (t : Finset Site) (X : Torus b.N) (i : Fin b.N) :=
  ∑ z ∈ t, sampleBump b.side R i z X ^ 2
def regionCount (b : Box) (R : ℝ) (t : Finset Site) (X : Torus b.N) :=
  ∑ i, localWall b R t X i

theorem localWall_smooth (hr : 0 < R) (hl : R < b.side/2) (t : Finset Site) (i : Fin b.N) :
    BoxSmooth b.side (fun X ↦ localWall b R t X i) :=
  BoxSmooth.finSum (s:=t) fun z _ ↦ (sampleBump_smooth b.side_pos hr hl i z).sq

theorem region_smooth (hr : 0 < R) (hl : R < b.side/2) (t : Finset Site) :
    BoxSmooth b.side (regionCount b R t) :=
  BoxSmooth.finSum (s:=univ) fun i _ ↦ localWall_smooth hr hl t i

theorem localWall_off (hr : 0 < R) (hl : R < b.side/2) (t : Finset Site)
    (i : Fin b.N) (a : Axis b.N) (hi : a.1 ≠ i) (X : Torus b.N) :
    axisD b.side a (fun Y ↦ localWall b R t Y i) X = 0 := by
  rcases a with ⟨k,c⟩
  have h (z : Site) := sampleBump_smooth b.side_pos hr hl i z
  unfold localWall
  rw [BoxSmooth.d_finSum (fun z _ ↦ (h z).sq) b.side_pos (k,c) X]
  refine sum_eq_zero fun z _ ↦ ?_
  rw [((h z).varies b.side_pos (k,c) X).squares.value,sampleBump_eq b.side_pos hr,
    anchor_D b.side _ i z X k c,ite_eq_right (show k ≠ i from hi),mul_zero]

theorem localWall_cost (ht : Spaced b.side R t) (hr : 0 < R) (hl : R < b.side/2)
    (i : Fin b.N) (X : Torus b.N) :
    realDir b.side (fun Y ↦ localWall b R t Y i) X ≤
      8*bumpExpense R * localWall b R t X i := by
  have he : ∑ z ∈ t, realDir b.side (sampleBump b.side R i z) X ≤ 2*bumpExpense R := by
    refine (sum_le_sum fun z _ ↦ sampleBump_cost b.side_pos hr hl i z X).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (bumpExpense_nn _))
      (ht.count b.side_pos le_rfl _)
  refine (realDir_sum_sq (t:=t) (fun z _ ↦ sampleBump_smooth b.side_pos hr hl i z)
    b.side_pos X).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem region_cost (ht : Spaced b.side R t) (hr : 0 < R) (hl : R < b.side/2) (X : Torus b.N) :
    realDir b.side (regionCount b R t) X ≤ 8*bumpExpense R * regionCount b R t X := by
  unfold regionCount
  rw [realDir_independent (localWall_smooth hr hl t) b.side_pos (localWall_off hr hl t),mul_sum]
  exact sum_le_sum fun i _ ↦ localWall_cost ht hr hl i X

theorem region_upper (hr : 0 < R) (t : Finset Site) (X : Torus b.N) :
    regionCount b R t X ≤ ∑ z ∈ t, localHits b R z X := by
  simp only [regionCount,localWall,localHits,sampleBump]
  rw [sum_comm]
  exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ ballBump_sq hr _

end CoulombBEC
