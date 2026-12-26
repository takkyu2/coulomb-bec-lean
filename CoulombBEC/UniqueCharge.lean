module

public import CoulombBEC.SingleCode

/-!
# Charging every recoverable pair to a different geometric code
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

open Roof

theorem marked_sum [NeZero m] (hτ : 0 < τ) (hu : C.Recorded p U)
    (hv : ∀ v ∈ U, 0 < v.2) (same : Prop)
    {F : Rides n m → ℝ} {s : ℝ} (hs : 0 ≤ s) {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ r, F r ≠ 0 → C.Feasible Y x p r)
    (hm : ∀ r, F r ≠ 0 → F r ≤ flag (U = ∅)*s +
      a*C.residueSum same U ((encoder n m).sign U r) p) :
    (∑ r, F r) ≤ s + a*C.remainder same U p := by
  classical
  let S := univ.filter fun r ↦ F r ≠ 0
  have hh (r) (hr : r ∈ S) : C.Feasible Y x p r := he r (mem_filter.mp hr).2
  have hi : Set.InjOn ((encoder n m).sign U) ↑S :=
    fun r hr t ht hz ↦ (hh r hr).unique (hh t ht) hu hz
  have hw : S.image ((encoder n m).sign U) ⊆ Pair.marks U := by
    intro z hz
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hz
    exact (hh _ hr).mark hu
  have hz : (∑ r ∈ S, F r) = ∑ r, F r :=
    sum_subset (subset_univ _) fun r hr hn ↦ of_not_not (fun he ↦ hn (mem_filter.mpr ⟨hr,he⟩))
  have ht := sum_le_sum (s:=S) (fun r hr ↦ hm r (mem_filter.mp hr).2)
  rw [sum_add_distrib,sum_const,← mul_sum] at ht
  rw [← hz]
  refine ht.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ ha))
  · rw [nsmul_eq_mul,← mul_assoc]
    refine mul_le_of_le_one_left hs ?_
    have hc : S.card ≤ (Pair.marks U).card := card_le_card_of_injOn _ (fun r hr ↦ (hh r hr).mark hu) hi
    by_cases he' : U = ∅
    · rw [flag_yes he',mul_one]
      refine (Nat.cast_le.mpr hc).trans ((Pair.marks_size hv).trans ?_)
      simp [he',Roof.weight]
    rw [flag_no he',mul_zero]
    exact zero_le_one
  unfold remainder
  exact sum_le_sum_of_injOn ((encoder n m).sign U) hi hw (fun _ _ ↦ le_rfl)
    (fun _ _ _ ↦ C.residueSum_nn same hτ _ _ _)

end Corridor

end CoulombBEC
