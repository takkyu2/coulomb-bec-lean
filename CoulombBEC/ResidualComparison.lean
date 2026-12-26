module

public import CoulombBEC.CrossPayment
public import CoulombBEC.RatioBand

/-!
# Removing and restoring all pairs except the two retained interacting groups
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {μ : j.Tracks → ℝ} {I J S : Finset (Fin b.N)} {C : Fin b.N → ℝ}
    {o u : j.Point}

def clearance (j : PathGrid b τ) (T : ℝ) (C : Fin b.N → ℝ)
    (I J S : Finset (Fin b.N)) (o u : j.Point) :=
  j.crossToll T C I J o u + j.internalToll T C S o u + j.crossToll T C (I ∪ J) S o u

def omitted (j : PathGrid b τ) (I J S : Finset (Fin b.N)) (o u : j.Point) (x : j.Tracks) :=
  let r := bringHome o x
  j.jointAct (I ∪ J ∪ S) r u - j.jointAct I r u - j.jointAct J r u

structure Groups (I J S : Finset (Fin b.N)) : Prop where
  separate : Disjoint I J
  singled : Disjoint (I ∪ J) S

theorem ClockOK.omitted (h : j.ClockOK T) (hg : Groups I J S)
    (hm : ∀ x, 0 ≤ μ x) (hp : ∀ i, 0 ≤ C i)
    (hi : ∀ i ∈ I ∪ J ∪ S, j.secured T μ i)
    (hf : ∀ i ∈ S, j.freeSlot T μ i (C i))
    (hc : ∀ i ∈ I, ∀ k ∈ J, j.touch T (o i) (o k) = 0) (u : j.Point) :
    Paid μ (j.omitted I J S o u) (j.clearance T C I J S o u) := by
  have ha (i) (hi' : i ∈ I ∪ J) := hi i (mem_union_left S hi')
  have hs (i) (hi' : i ∈ S) := hi i (mem_union_right _ hi')
  have h₁ := h.cross hm hp hg.separate (fun i hi' ↦ ha i (mem_union_left J hi'))
    (fun i hi' ↦ ha i (mem_union_right I hi')) (o:=o) (fun i hI k hJ ↦ Or.inl (hc i hI k hJ)) u
  have h₂ := h.internal hm hp hs hf o u
  have h₃ := h.cross hm hp hg.singled ha hs (o:=o)
    (fun _ _ k hk ↦ Or.inr (Or.inr (hf k hk))) u
  convert (h₁.add h₂).add h₃ using 1
  funext x
  simp only [PathGrid.omitted,crossAct,j.jointAct_union hg.singled,j.jointAct_union hg.separate]
  ring
  rfl

theorem ClockOK.release (h : j.ClockOK T) (hg : Groups I J S)
    (hm : ∀ x, 0 ≤ μ x) (hp : ∀ i, 0 ≤ C i)
    (hi : ∀ i ∈ I ∪ J ∪ S, j.secured T μ i)
    (hf : ∀ i ∈ S, j.freeSlot T μ i (C i))
    (hc : ∀ i ∈ I, ∀ k ∈ J, j.touch T (o i) (o k) = 0) (u : j.Point) :
    RatioBand (𝔼 x, μ x * exp (-j.omitted I J S o u x)) (𝔼 x, μ x)
      (j.clearance T C I J S o u) := by
  have he := (h.omitted hg hm hp hi hf hc u).mass hm
  exact ⟨Finset.expect_nonneg (fun x _ ↦ hm x),he.1,he.2⟩

end PathGrid

end CoulombBEC
