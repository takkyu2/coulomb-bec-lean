module

public import CoulombBEC.OrderedSteps
public import CoulombBEC.ProductMoment

/-!
# Summable insertion costs at a nested family of cumulative displacements
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [LinearOrder I] [AddCommGroup A] [Fintype A] [DecidableEq A]
  {T : ℕ} {p : A → ℝ} {H : (Fin T → A) → ℝ} {G : I → A → ℝ}
  {r : Finset (Fin T)} {J : I → Finset (Fin T)} {u : Finset I} {s : ℝ}

def segmentTest (J : I → Finset (Fin T)) (G : I → A → ℝ) (x : Fin T → A) (i : I) :=
  G i (∑ k ∈ J i, x k)

def SmallInsertions (p : A → ℝ) (G : I → A → ℝ) (u : Finset I) (s : ℝ) (T : ℕ) :=
  ∀ i ∈ u, ∀ n, 0 < n → n ≤ T → Pays p (G i) n (bridgeSlice s n / 8)

theorem segment_sum (hp : ∀ a, 0 ≤ p a) (hs : 0 < s) (ht : T*s ≤ 1)
    (hh : AtSteps r H) (hn : ∀ x, 0 ≤ H x) (hg : SmallInsertions p G u s T)
    (hj : ∀ i ∈ u, r ⊂ J i) (hi : StrictMonoOn J (u:Set I)) :
    (∑ i ∈ u, stepAvg p (fun x ↦ H x * segmentTest J G x i)) ≤ stepAvg p H / 2 := by
  let d := fun i ↦ (J i).card-r.card
  have hd (i) (h : i ∈ u) : d i ∈ Icc 1 T := by
    have hx := card_lt_card (hj i h)
    have hy := card_le_univ (J i)
    rw [Fintype.card_fin] at hy
    rw [mem_Icc]
    unfold d
    omega
  have hd' : StrictMonoOn d (u:Set I) := by
    intro i h₁ j h₂ hij
    have hx := card_lt_card (hj i h₁)
    have hy := card_lt_card (hi h₁ h₂ hij)
    unfold d
    omega
  have hu := slices_le u hs ht hd hd'.injOn
  have h (i) (hc : i ∈ u) :
      stepAvg p (fun x ↦ H x * segmentTest J G x i) ≤
        stepAvg p H * (bridgeSlice s (d i) / 8) := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp (hd i hc)
    exact step_segment hp (hj i hc).1 hh hn (hg i hc _ ha hb)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,← sum_div]
  linarith only [mul_le_mul_of_nonneg_left hu (stepAvg_nn hp hn)]

omit [Fintype A] [DecidableEq A] in
theorem marks_at (hi : StrictMonoOn J (u:Set I)) (G : I → A → ℝ)
    {j : I} (hj : j ∈ u) :
    AtSteps (J j) (fun x ↦ marked u (segmentTest J G x) j) := by
  intro k hk x a
  have hn := mem_compl.mp hk
  simp only [marked,segmentTest,unchanged_sum hn]
  refine congrArg (· * G j (∑ l ∈ J j, x l)) (prod_congr rfl fun t ht ↦ ?_)
  have h := (hi (mem_filter.mp ht).1 hj (mem_filter.mp ht).2).1
  rw [unchanged_sum (show k ∉ J t from fun hh ↦ hn (h hh))]

end CoulombBEC
