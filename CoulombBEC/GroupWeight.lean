module

public import CoulombBEC.ResidualComparison
public import CoulombBEC.PinnedCoordinates

/-!
# Products of labelled bridge factors retaining just one internal interaction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {I J S : Finset (Fin b.N)} {g : Fin b.N → j.Track → ℝ}

def groupWeight (j : PathGrid b τ) (I : Finset (Fin b.N)) (o u : j.Point)
    (g : Fin b.N → j.Track → ℝ) (x : j.Tracks) :=
  batchWeight I g x * exp (-j.jointAct I (bringHome o x) u)

def Confined (j : PathGrid b τ) (T : ℝ) (I : Finset (Fin b.N))
    (g : Fin b.N → j.Track → ℝ) :=
  ∀ i ∈ I, ∀ a, 0 ≤ g i a ∧ (g i a ≠ 0 → j.trapped T a)

theorem Confined.sub (h : j.Confined T I g) (hs : S ⊆ I) : j.Confined T S g :=
  fun i hi ↦ h i (hs hi)

theorem Confined.batch (h : j.Confined T I g) (x : j.Tracks) :
    0 ≤ batchWeight I g x := batch_nn (fun i hi a ↦ (h i hi a).1) x

theorem Confined.group (h : j.Confined T I g) (o u : j.Point) (x : j.Tracks) :
    0 ≤ j.groupWeight I o u g x := mul_nonneg (h.batch x) (exp_pos _).le

theorem Confined.force (h : j.Confined T I g) (x : j.Tracks) (hx : batchWeight I g x ≠ 0) :
    ∀ i ∈ I, j.trapped T (x i) :=
  fun i hi ↦ (h i hi _).2 (prod_ne_zero_iff.mp hx _ hi)

theorem group_uses (j : PathGrid b τ) (I : Finset (Fin b.N)) (o u : j.Point)
    (g : Fin b.N → j.Track → ℝ) : Uses I (j.groupWeight I o u g) := by
  intro x y hxy
  have he : j.jointAct I (bringHome o x) u = j.jointAct I (bringHome o y) u := by
    unfold jointAct doubleLayer
    refine congrArg (· / (4*b.density)) ?_
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun k hk ↦ ?_
    rw [dipoleAct_home,dipoleAct_home,hxy _ hi,hxy _ (mem_erase.mp hk).2]
  rw [groupWeight,groupWeight,(uses_batch I g) x y hxy,he]

theorem group_eq (j : PathGrid b τ) (I : Finset (Fin b.N)) {o o' : j.Point}
    (u : j.Point) {g g' : Fin b.N → j.Track → ℝ}
    (he : ∀ i ∈ I, o i = o' i) (hg : ∀ i ∈ I, g i = g' i) :
    j.groupWeight I o u g = j.groupWeight I o' u g' := by
  funext x
  have ha : j.jointAct I (bringHome o x) u = j.jointAct I (bringHome o' x) u := by
    unfold jointAct doubleLayer
    refine congrArg (· / (4*b.density)) ?_
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun k hk ↦ ?_
    rw [dipoleAct_home,dipoleAct_home,he _ hi,he _ (mem_erase.mp hk).2]
  rw [groupWeight,groupWeight,ha]
  exact congrArg (· * _) (prod_congr rfl fun i hi ↦ congrFun (hg _ hi) (x i))

end PathGrid

end CoulombBEC
