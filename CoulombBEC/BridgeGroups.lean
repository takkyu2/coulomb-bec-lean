module

public import CoulombBEC.ResamplingKernel

/-!
# Realisation of the resampling estimates by confined Coulomb groups
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {I J S U L : Finset (Fin b.N)} {g : Fin b.N → j.Track → ℝ}
    {C : Fin b.N → ℝ} {o : j.Point}

def tagMass (j : PathGrid b τ) (S : Finset (Fin b.N)) (g : Fin b.N → j.Track → ℝ) :=
  ∏ i ∈ S, 𝔼 a, g i a

structure Chamber (j : PathGrid b τ) (T : ℝ) (I J S : Finset (Fin b.N))
    (o : j.Point) (g : Fin b.N → j.Track → ℝ) (C : Fin b.N → ℝ) : Prop where
  valid : j.ClockOK T
  split : Groups I J S
  prices : ∀ i, 0 ≤ C i
  active : j.Confined T (I ∪ J ∪ S) g
  special : ∀ i ∈ S, j.Credit T (g i) (C i)
  clear : ∀ i ∈ I, ∀ k ∈ J, j.touch T (o i) (o k) = 0

namespace Chamber

variable (h : j.Chamber T I J S o g C)
include h

theorem mass_nn : 0 ≤ j.tagMass S g :=
  prod_nonneg fun i hi ↦ Finset.expect_nonneg fun x _ ↦ (h.special i hi).nn x

theorem comparison (u : j.Point) (hU : U = I ∪ J ∪ S) (hL : L = J ∪ S) :
    Comparison L J (j.groupWeight U o u g) (j.groupWeight I o u g)
      (j.groupWeight J o u g) (j.tagMass S g) (j.clearance T C I J S o u) := by
  subst U L
  refine ⟨h.active.group o u,(h.active.sub
    (show J ⊆ I ∪ J ∪ S from subset_union_right.trans subset_union_left)).group o u,
    h.mass_nn,fun q hq hu x ↦ ?_⟩
  have he := h.valid.resample h.split h.prices h.active h.special h.clear u hq
    (hu.mono fun _ hi ↦ mem_compl.mpr (Finset.disjoint_left.mp h.split.last hi)) x
  rw [(hu.both (j.group_uses J o u g)).redraw (subset_refl _) x] at he
  exact he

theorem integrated (u : j.Point) (hU : U = I ∪ J ∪ S) (q : j.Tracks → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hu : Uses (I ∪ J) q) :
    RatioBand (𝔼 x, q x * j.groupWeight U o u g x)
      ((𝔼 x, q x * (j.groupWeight I o u g x * j.groupWeight J o u g x)) *
        j.tagMass S g) (j.clearance T C I J S o u) := by
  subst U
  have he := h.valid.groups h.split h.prices h.active h.special h.clear u hq
    (hu.mono fun _ hi ↦ mem_compl.mpr (Finset.disjoint_left.mp h.split.singled hi))
  have hh := hu.both ((j.group_uses I o u g).merge (j.group_uses J o u g))
  rw [tagMass,← avg_batch,← hh.independent (uses_batch S g) h.split.singled]
  simpa only [twoGroups,mul_assoc] using he

theorem proposal (u : j.Point) (hU : U = I ∪ J ∪ S) :
    RatioBand (𝔼 x, j.groupWeight U o u g x)
      ((𝔼 x, j.groupWeight I o u g x) * (𝔼 x, j.groupWeight J o u g x) *
        j.tagMass S g) (j.clearance T C I J S o u) := by
  have he := h.integrated u hU (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl)
  simp only [one_mul] at he
  rw [← (j.group_uses I o u g).independent (j.group_uses J o u g) h.split.separate]
  exact he

end Chamber
end PathGrid

end CoulombBEC
