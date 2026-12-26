module

public import CoulombBEC.MixedStep
public import CoulombBEC.CloudDipoles

/-!
# Neutrality gives a summable interaction on a sparse family of sites
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

theorem neutral_test {D : J → ℝ} {f : J → ℝ} {c M : ℝ}
    (hn : ∑ y, D y = 0) (ht : ∑ y, |D y| ≤ 2) (hm : 0 ≤ M)
    (hf : ∀ y, D y ≠ 0 → |f y-c| ≤ M/2) : |∑ y, f y * D y| ≤ M := by
  have he : ∑ y, f y * D y = ∑ y, (f y-c) * D y := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hn,mul_zero,sub_zero]
  rw [he]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (show M/2 * ∑ y, |D y| ≤ M by
    linarith only [mul_le_mul_of_nonneg_left ht hm]))
  rw [mul_sum]
  refine sum_le_sum fun y _ ↦ ?_
  by_cases hy : D y = 0
  · simp [hy]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hf y hy) (abs_nonneg _)

namespace CloudDipoles
variable (h : CloudDipoles b z a μ e)
include h

omit [Fintype Q] in
theorem signal_step (hl : 1 < b.side/2) (w : Bool) (q : Q) (x y : Site)
    (hy : siteRadius b.side y ≤ 1) :
    |cloudSignal b.side a e w q (x+y) - cloudSignal b.side a e w q x| ≤
      mixedPrice * cubeTail (siteRadius b.side (x-z q)) * siteRadius b.side y := by
  have hh := mul_pos mixedPrice_pos (cubeTail_pos (radius_nn b.side_pos (x-z q)))
  rw [cloudSignal,cloudSignal,← sum_sub_distrib]
  simp only [← sub_mul]
  refine neutral_test (c:=rowCloud b.side w (x+y-z q)-rowCloud b.side w (x-z q))
    (h.neutral q) (h.mass q) (mul_nonneg hh.le (radius_nn b.side_pos _)) ?_
  intro t ht
  have hs : siteRadius b.side (z q-a t) ≤ 1/4 := by
    rw [radius_flip]; exact h.localize q t ht
  have hc := rowCloud_mixed hl w (x-z q) (y:=y) (z:=z q-a t) hy (by linarith only [hs])
  simp only [spaceStep,show x-a t+y=x+y-a t by abel,
    show x-z q+(z q-a t)=x-a t by abel,show x-z q+y=x+y-z q by abel] at hc
  refine hc.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs])
    (mul_nonneg hh.le (radius_nn b.side_pos _))

omit [Fintype Q] in
theorem coupling (hl : 1 < b.side/2) (q r : Q) :
    mutualProbes b.side a e q r ≤ mixedPrice * cubeTail (siteRadius b.side (z r-z q)) := by
  have hh := mul_pos mixedPrice_pos (cubeTail_pos (radius_nn b.side_pos (z r-z q)))
  refine neutral_test (c:=cloudSignal b.side a e true q (z r))
    (h.neutral r) (h.mass r) hh.le ?_
  intro t ht
  have hs : siteRadius b.side (a t-z r) ≤ 1/4 := h.localize r t ht
  have hc := h.signal_step hl true q (z r) (a t-z r) (by linarith only [hs])
  rw [show z r+(a t-z r)=a t by abel] at hc
  refine hc.trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs]) hh.le

end CloudDipoles

end CoulombBEC
