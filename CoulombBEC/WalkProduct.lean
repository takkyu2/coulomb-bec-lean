module

public import CoulombBEC.SegmentSum

/-!
# Uniform unconditioned product moments for positive small insertions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [LinearOrder I] [AddCommGroup A] [Fintype A] [DecidableEq A]
  {T : ℕ} {p : A → ℝ} {G : I → A → ℝ}
  {J : I → Finset (Fin T)} {u : Finset I} {s : ℝ}

def stageProduct (u : Finset I) (J : I → Finset (Fin T)) (G : I → A → ℝ)
    (x : Fin T → A) := ∏ i ∈ u, (1 + segmentTest J G x i)

theorem stage_bound (hp : ∀ a, 0 ≤ p a) (hs : 0 < s) (ht : T*s ≤ 1)
    (hn : ∀ i ∈ u, ∀ z, 0 ≤ G i z) (hg : SmallInsertions p G u s T)
    (hj : ∀ i ∈ u, (J i).Nonempty) (hi : StrictMonoOn J (u:Set I)) :
    stepAvg p (stageProduct u J G) ≤ 2 * (𝔼 a, p a)^T := by
  rw [← stepAvg_const]
  simp only [stepAvg,mul_one,stageProduct]
  refine product_moment (v:=segmentTest J G) ?_ ?_
  · have hh : AtSteps (∅ : Finset (Fin T)) (fun _ : Fin T → A ↦ (1:ℝ)) := by
      intros _ _ _ _; rfl
    have hu (i) (h : i ∈ u) : (∅ : Finset (Fin T)) ⊂ J i := empty_ssubset.mpr (hj i h)
    simpa only [stepAvg,one_mul,mul_one] using segment_sum hp hs ht hh
      (fun _ ↦ zero_le_one) hg hu hi
  intro j h
  let v := u.filter (j < ·)
  have hh : SmallInsertions p G v s T := fun i he ↦ hg i (mem_filter.mp he).1
  have hu (i) (ht' : i ∈ v) : J j ⊂ J i := hi h (mem_filter.mp ht').1 (mem_filter.mp ht').2
  have hv : StrictMonoOn J (v:Set I) := hi.mono (show (v:Set I) ⊆ u from filter_subset ..)
  have hx := segment_sum hp hs ht (marks_at hi G h) (fun x ↦
    marks_nn u (v:=segmentTest J G x) (fun i hi ↦ hn i hi _) h) hh hu hv
  simpa only [stepAvg,← mul_assoc,v] using hx

omit [LinearOrder I] [Fintype A] [DecidableEq A] in
theorem stage_at {r : Finset (Fin T)} (h : ∀ i ∈ u, J i ⊆ r) (G : I → A → ℝ) :
    AtSteps r (stageProduct u J G) := by
  intro k hk x a
  unfold stageProduct
  refine prod_congr rfl fun i hi ↦ ?_
  rw [segmentTest,unchanged_sum (show k ∉ J i from fun hn ↦ mem_compl.mp hk (h i hi hn))]
  rfl

end CoulombBEC
