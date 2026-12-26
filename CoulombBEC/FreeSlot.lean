module

public import CoulombBEC.BridgeCredit
public import CoulombBEC.MeanPrice

/-!
# A Coulomb pair may be paid by either movable label under unnormalised averages
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T C D : ℝ} {j : PathGrid b τ} {g : j.Track → ℝ}
    {μ : j.Tracks → ℝ} {i k : Fin b.N}

def freeSlot (j : PathGrid b τ) (T : ℝ) (μ : j.Tracks → ℝ) (i : Fin b.N) (C : ℝ) :=
  ∀ x : j.Tracks, j.Credit T (fun v ↦ μ (Function.update x i v)) C

def secured (j : PathGrid b τ) (T : ℝ) (μ : j.Tracks → ℝ) (k : Fin b.N) :=
  ∀ x : j.Tracks, μ x ≠ 0 → j.trapped T (x k)

theorem Credit.mult (h : j.Credit T g C) (hd : 0 ≤ D) :
    j.Credit T (fun x ↦ D * g x) C := by
  refine ⟨fun x ↦ mul_nonneg hd (h.nn x),fun x hx ↦ h.narrow x
    (right_ne_zero_of_mul hx),fun o p y ↦ ?_⟩
  simp only [mul_assoc D,← mul_expect]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h.incoming o p y) hd

theorem freeSlot.of_factor (hg : j.Credit T g C) {d : j.Tracks → ℝ}
    (hd : ∀ x, 0 ≤ d x)
    (he : ∀ x v, μ (Function.update x i v) = d x * g v) :
    j.freeSlot T μ i C := by
  intro x
  simp only [he]
  exact hg.mult (hd x)

theorem freeSlot.cost (h : j.freeSlot T μ i C) (hk : j.secured T μ k)
    (hne : i ≠ k) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 1 < b.side/2)
    (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1) (o p u v : j.Vertex) :
    MeanBound μ (fun x ↦ j.costPair o p u v (x i) (x k))
      (j.edgeFloor T o p u v + j.touch T o p * C) := by
  refine MeanBound.slice i fun x ↦ ?_
  simp only [Function.update_self,Function.update_of_ne hne.symm]
  by_cases hx : ∃ w, μ (Function.update x i w) ≠ 0
  · obtain ⟨w,hw⟩ := hx
    have ha := hk _ hw
    rw [Function.update_of_ne hne.symm] at ha
    exact (h x).pair hτ hτ' hl ht hr hu o p u v ha
  push Not at hx
  simp [MeanBound,hx]

theorem gap_flip (j : PathGrid b τ) (o p : j.Vertex) :
    siteRadius b.side (j.gap o p) = siteRadius b.side (j.gap p o) := by
  simp only [gap,map_sub]
  exact radius_flip ..

theorem touch_flip (j : PathGrid b τ) (T : ℝ) (o p : j.Vertex) :
    j.touch T o p = j.touch T p o := by
  rw [touch,touch,within,within,j.gap_flip]

theorem edgeFloor_flip (j : PathGrid b τ) (T : ℝ) (o p u v : j.Vertex) :
    j.edgeFloor T o p u v = j.edgeFloor T p o v u := by
  simp only [edgeFloor,edgePrice,doublePrice,neutralWeight,monoWeight]
  rw [j.touch_flip,j.gap_flip o p,j.gap_flip u v,and_comm (a:=o≠u)]
  ring

end PathGrid

end CoulombBEC
