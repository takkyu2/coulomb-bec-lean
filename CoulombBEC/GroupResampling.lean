module

public import CoulombBEC.RetainedGroups
public import CoulombBEC.GroupAverages

/-!
# A conditional comparison with the complementary group held fixed
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {I J S : Finset (Fin b.N)} {g : Fin b.N → j.Track → ℝ}
    {C : Fin b.N → ℝ} {q : j.Tracks → ℝ} {o : j.Point}

theorem Groups.first (h : Groups I J S) : Disjoint I (J ∪ S) :=
  disjoint_union_right.mpr ⟨h.separate,(disjoint_union_left.mp h.singled).1⟩

theorem Groups.last (h : Groups I J S) : Disjoint J S :=
  (disjoint_union_left.mp h.singled).2

theorem Groups.redraw (h : Groups I J S) (hu : Uses Sᶜ q)
    (o u : j.Point) (g : Fin b.N → j.Track → ℝ) (x : j.Tracks) :
    CoulombBEC.redraw (J ∪ S) (fun z ↦ q z * j.twoGroups I J S o u g z) x =
      j.groupWeight I o u g x *
      CoulombBEC.redraw J (fun z ↦ q z * j.groupWeight J o u g z) x *
        ∏ i ∈ S, 𝔼 a, g i a := by
  have hs : Uses Sᶜ (j.groupWeight J o u g) :=
    (j.group_uses J o u g).mono (fun _ hi ↦ mem_compl.mpr (Finset.disjoint_left.mp h.last hi))
  rw [← avg_batch]
  have he := redraw_union_prod h.last (hu.both hs) (uses_batch S g) x
  rw [mul_assoc,← he,← redraw_scale]
  unfold CoulombBEC.redraw
  refine expect_congr rfl fun y _ ↦ ?_
  dsimp only
  rw [twoGroups,(j.group_uses I o u g).keep h.first]
  ring

theorem ClockOK.resample (h : j.ClockOK T) (hG : Groups I J S)
    (hp : ∀ i, 0 ≤ C i) (hg : j.Confined T (I ∪ J ∪ S) g)
    (hf : ∀ i ∈ S, j.Credit T (g i) (C i))
    (hc : ∀ i ∈ I, ∀ k ∈ J, j.touch T (o i) (o k) = 0) (u : j.Point)
    (hq : ∀ x, 0 ≤ q x) (hu : Uses Sᶜ q) (x : j.Tracks) :
    RatioBand (redraw (J ∪ S) (fun z ↦ q z * j.groupWeight (I ∪ J ∪ S) o u g z) x)
      (j.groupWeight I o u g x * redraw J (fun z ↦ q z * j.groupWeight J o u g z) x *
        ∏ i ∈ S, 𝔼 a, g i a) (j.clearance T C I J S o u) := by
  have hh : Uses Sᶜ (holdRest (J ∪ S) x) := by
    refine (uses_batch (J ∪ S)ᶜ (fun i a ↦ atom (x i - a))).mono ?_
    exact compl_le_compl (show S ⊆ J ∪ S from subset_union_right)
  rw [← hG.redraw hu o u g x,redraw_eq,redraw_eq]
  simpa only [mul_assoc] using h.groups hG hp hg hf hc u
    (fun y ↦ mul_nonneg (hold_nn (J ∪ S) x y) (hq y)) (hh.both hu)

end PathGrid

end CoulombBEC
