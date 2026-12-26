module

public import CoulombBEC.Rms

/-!
# Conditional drifts revealed one labelled track at a time
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N : ℕ} {A : Type} [Fintype A] [Zero A] [DecidableEq A]

def preceding (i : Fin N) (x : Fin N → A) (j : Fin N) :=
  if j < i then x j else 0

def pastClass (i : Fin N) (z : Fin N → A) :=
  univ.filter (fun y ↦ preceding i y = z)

def driftCell (M : (Fin N → A) → ℝ) (ζ : A → ℝ) (i : Fin N) (z : Fin N → A) :=
  (∑ y ∈ pastClass i z, M y * ζ (y i)) / ∑ y ∈ pastClass i z, M y

def trackDrift (M : (Fin N → A) → ℝ) (ζ : A → ℝ) (i : Fin N) (x : Fin N → A) :=
  driftCell M ζ i (preceding i x)

variable {M : (Fin N → A) → ℝ} {ζ : A → ℝ}

omit [Fintype A] [DecidableEq A] in
theorem past_congr {i : Fin N} {x y : Fin N → A} (h : ∀ j, j < i → x j = y j) :
    preceding i x = preceding i y := by
  funext j
  by_cases hj : j < i <;> simp [preceding,hj,h j]

theorem drift_total (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (i : Fin N) (z : Fin N → A) :
    (∑ x ∈ pastClass i z, M x) * driftCell M ζ i z =
      ∑ x ∈ pastClass i z, M x * ζ (x i) := by
  by_cases hc : (pastClass i z).Nonempty
  · exact mul_div_cancel₀ _ (sum_pos (fun x _ ↦ hm x) hc).ne'
  · simp [not_nonempty_iff_eq_empty.mp hc]

theorem trackDrift_bound (hm : ∀ x, 0 < M x) (hz : ∀ a, |ζ a| ≤ 1)
    (i : Fin N) (x : Fin N → A) : |trackDrift M ζ i x| ≤ 1 := by
  let s := pastClass i (preceding i x)
  have hc : s.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ x,rfl⟩⟩
  have hp : 0 < ∑ y ∈ s, M y := sum_pos (fun y _ ↦ hm y) hc
  unfold trackDrift driftCell
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ ?_)
  rw [abs_mul,abs_of_pos (hm y)]
  exact mul_le_of_le_one_right (hm y).le (hz _)

omit [Fintype A] [DecidableEq A] in
theorem preceding_lt {i j : Fin N} (h : j < i) (x : Fin N → A) :
    preceding i x j = x j := ite_eq_left h

theorem drift_mean (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (i : Fin N)
    {G : (Fin N → A) → ℝ} (hg : ∀ x, G x = G (preceding i x)) :
    (𝔼 x, M x * (G x * ζ (x i))) = 𝔼 x, M x * (G x * trackDrift M ζ i x) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,← sum_fiberwise univ (preceding i),
    ← sum_fiberwise univ (preceding i) (fun x ↦ M x * (G x * trackDrift M ζ i x))]
  refine congrArg (· / _) (sum_congr rfl fun z _ ↦ ?_)
  refine Eq.trans (b:=G z * ∑ x ∈ pastClass i z, M x * ζ (x i)) ?_ ?_
  · rw [mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [hg y,(mem_filter.mp hy).2,mul_left_comm]
  · rw [← drift_total hm ζ i,sum_mul,mul_sum]
    refine sum_congr rfl fun y hy ↦ ?_
    rw [trackDrift,hg y,(mem_filter.mp hy).2,mul_left_comm]

theorem drift_own (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (i : Fin N) :
    (𝔼 x, M x * (trackDrift M ζ i x * ζ (x i))) =
      𝔼 x, M x * (trackDrift M ζ i x)^2 := by
  simp_rw [sq]
  refine drift_mean hm ζ i (G:=trackDrift M ζ i) fun x ↦ ?_
  exact congrArg (driftCell M ζ i) (past_congr fun j h ↦ (preceding_lt h x).symm)

end CoulombBEC
