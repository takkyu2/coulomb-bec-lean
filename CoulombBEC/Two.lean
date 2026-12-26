module

public import CoulombBEC.Ratio

/-!
# Restriction of an ordered particle sum to two prescribed incoming modes
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {p r q : Wave}

def pairCount (p r : Wave) (x : Config N) :=
  countMode p x * (countMode r x - tick p r)

def two (p r : Wave) (F : Fin N → Fin N → Config N → ℝ) :=
  ∑ i, ∑ j, ∑' x, if i ≠ j ∧ x i = p ∧ x j = r then F i j x else 0

theorem two_congr {F G : Fin N → Fin N → Config N → ℝ}
    (he : ∀ i j x, i ≠ j → x i = p → x j = r → F i j x = G i j x) :
    two p r F = two p r G := by
  unfold two
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ tsum_congr fun x ↦ ?_
  split
  · rename_i h
    exact he i j x h.1 h.2.1 h.2.2
  rfl

theorem two_shift (p r q : Wave) (F : Fin N → Fin N → Config N → ℝ) :
    two (p + q) (r - q) F =
      two p r (fun i j x ↦ F i j (x + transfer i j q)) := by
  unfold two
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [← tsum_shift _ (transfer i j q)]
  refine tsum_congr fun x ↦ ?_
  by_cases h : i = j
  · simp [h]
  simp [h, sub_eq_add_neg]

theorem pairCount_eq (p r : Wave) (x : Config N) :
    pairCount p r x = ∑ i, ∑ j, if i ≠ j ∧ x i = p ∧ x j = r then (1 : ℝ) else 0 := by
  unfold pairCount
  rw [countMode, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = p
  · rw [ite_eq_left hi, one_mul, countMode, ← hi]
    have ht : tick (x i) r = ∑ j : Fin N, if i = j then tick (x i) r else 0 := by simp
    rw [ht, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : i = j
    · subst j; simp [tick]
    simp [hj]
  simp [hi]

theorem two_eval (p r : Wave) {f : Config N → ℝ} (hf : Summable f) :
    two p r (fun _ _ ↦ f) = ∑' x, pairCount p r x * f x := by
  let g (i j : Fin N) (x : Config N) := if i ≠ j ∧ x i = p ∧ x j = r then f x else 0
  have hg (i j : Fin N) : Summable (g i j) :=
    by
      convert hf.indicator {x | i ≠ j ∧ x i = p ∧ x j = r} using 1
      ext x
      simp [g, Set.indicator]
  have hh (i : Fin N) : Summable (fun x ↦ ∑ j, g i j x) :=
    summable_sum fun j _ ↦ hg i j
  change (∑ i, ∑ j, ∑' x, g i j x) = _
  have hi (i : Fin N) : (∑ j, ∑' x, g i j x) = ∑' x, ∑ j, g i j x :=
    (Summable.tsum_finsetSum (s := univ) (fun j _ ↦ hg i j)).symm
  simp_rw [hi]
  rw [← Summable.tsum_finsetSum (s := univ) (fun i _ ↦ hh i)]
  refine tsum_congr fun x ↦ ?_
  simp only [pairCount_eq, sum_mul, ite_mul, one_mul, zero_mul, g]

theorem pairCount_zero (x : Config N) : pairCount 0 0 x = holes x := by
  simp [pairCount, holes, tick]

theorem pairCount_ne (h : p ≠ r) (x : Config N) :
    pairCount p r x = countMode p x * countMode r x := by
  simp [pairCount, tick, h]

theorem two_zero (p r : Wave) (N : ℕ) :
    two p r (fun (_ _ : Fin N) _ ↦ 0) = 0 := by simp [two]

end CoulombBEC
