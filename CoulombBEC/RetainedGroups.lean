module

public import CoulombBEC.GroupWeight

/-!
# Keeping the two internal path ensembles under any nonnegative exterior test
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

def twoGroups (j : PathGrid b τ) (I J S : Finset (Fin b.N)) (o u : j.Point)
    (g : Fin b.N → j.Track → ℝ) (x : j.Tracks) :=
  j.groupWeight I o u g x * j.groupWeight J o u g x * batchWeight S g x

theorem Groups.labels (h : Groups I J S) {A : Type} (f : Fin b.N → A → ℝ) (x : Fin b.N → A) :
    batchWeight (I ∪ J ∪ S) f x =
      batchWeight I f x * batchWeight J f x * batchWeight S f x := by
  unfold batchWeight
  rw [prod_union h.singled,prod_union h.separate]

theorem Groups.restore (h : Groups I J S) (o u : j.Point) (g : Fin b.N → j.Track → ℝ)
    (x : j.Tracks) :
    j.groupWeight (I ∪ J ∪ S) o u g x =
      j.twoGroups I J S o u g x * exp (-j.omitted I J S o u x) := by
  simp only [twoGroups,groupWeight,omitted,h.labels]
  generalize j.jointAct (I ∪ J ∪ S) (bringHome o x) u = a
  generalize j.jointAct I (bringHome o x) u = c
  generalize j.jointAct J (bringHome o x) u = d
  have he : exp (-c) * exp (-d) * exp (-(a-c-d)) = exp (-a) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [← he]
  ring

theorem batch_slot {i : Fin b.N} (hi : i ∈ S) (hg : j.Confined T S g)
    (hc : j.Credit T (g i) (C i)) (hq : ∀ x, 0 ≤ q x)
    (hu : Uses Sᶜ q) :
    j.freeSlot T (fun x ↦ q x * batchWeight S g x) i (C i) := by
  refine freeSlot.of_factor hc (d:=fun x ↦ q x * batchWeight (S.erase i) g x)
    (fun x ↦ mul_nonneg (hq x) ((hg.sub (erase_subset i S)).batch x)) ?_
  intro x v
  rw [hu.update (by simpa using hi),batch_update hi,mul_assoc]

theorem ClockOK.groups (h : j.ClockOK T) (hG : Groups I J S)
    (hp : ∀ i, 0 ≤ C i) (hg : j.Confined T (I ∪ J ∪ S) g)
    (hf : ∀ i ∈ S, j.Credit T (g i) (C i))
    (hc : ∀ i ∈ I, ∀ k ∈ J, j.touch T (o i) (o k) = 0) (u : j.Point)
    (hq : ∀ x, 0 ≤ q x) (hu : Uses Sᶜ q) :
    RatioBand (𝔼 x, q x * j.groupWeight (I ∪ J ∪ S) o u g x)
      (𝔼 x, q x * j.twoGroups I J S o u g x) (j.clearance T C I J S o u) := by
  have hI := hg.sub (show I ⊆ I ∪ J ∪ S by exact subset_union_left.trans subset_union_left)
  have hJ := hg.sub (show J ⊆ I ∪ J ∪ S by exact subset_union_right.trans subset_union_left)
  have hS := hg.sub (show S ⊆ I ∪ J ∪ S from subset_union_right)
  let w := fun x ↦ q x * (j.groupWeight I o u g x * j.groupWeight J o u g x)
  let μ := fun x ↦ w x * batchWeight S g x
  have hw (x) : 0 ≤ w x := mul_nonneg (hq x) (mul_nonneg (hI.group o u x) (hJ.group o u x))
  have hs : Uses Sᶜ w := by
    have he := ((j.group_uses I o u g).merge (j.group_uses J o u g)).mono
      (show I ∪ J ⊆ Sᶜ from fun i hi ↦ mem_compl.mpr (Finset.disjoint_left.mp hG.singled hi))
    simpa only [union_idempotent] using hu.merge he
  have hm (x) : 0 ≤ μ x := mul_nonneg (hw x) (hS.batch x)
  have hn (x) : μ x = q x * j.twoGroups I J S o u g x := mul_assoc ..
  have hi (i) (hi' : i ∈ I ∪ J ∪ S) : j.secured T μ i := by
    intro x hx
    apply hg.force x _ i hi'
    intro he
    exact hx (by
      rw [hn]
      have ha := hG.restore o u g x
      rw [groupWeight,he,zero_mul] at ha
      rw [(mul_eq_zero.mp ha.symm).resolve_right (exp_pos _).ne',mul_zero])
  have ha := h.release hG hm hp hi (fun i hi' ↦ batch_slot hi' hS (hf i hi') hw hs) hc u
  simp only [hn,mul_assoc] at ha
  simpa only [hG.restore o u g,mul_assoc] using ha

end PathGrid

end CoulombBEC
