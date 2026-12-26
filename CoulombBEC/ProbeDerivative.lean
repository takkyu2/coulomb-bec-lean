module

public import CoulombBEC.LogHessian
public import CoulombBEC.GroundTransform

/-!
# The derivative of a ground-state Fourier multiplier in a selected coordinate
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {ψ z : Amp N} {ι : Type*}

theorem probe_mixed (hf : Domain ℓ ψ) (hg : Domain ℓ z) (s : Finset ι)
    (u : ι → Config N) (c d : ι → ℝ) :
    dot (probe s u c ψ) (probe s u d z) =
      ∑ i ∈ s, ∑ j ∈ s, c i * d j * dot (move (u i) ψ) (move (u j) z) := by
  change dot (probe s u c ψ) (∑ j ∈ s, d j • move (u j) z) = _
  rw [dot_sum _ (hf.probe s u c) (fun j _ ↦ (hg.move _).scalar _),sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [dot_mul,dot_swap,probe,dot_sum _ (hg.move _) (fun i _ ↦ (hf.move _).scalar _),mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [dot_mul,dot_swap]
  ring

theorem probe_momentum (ℓ : ℝ) (a : Axis N) (s : Finset ι)
    (u : ι → Config N) (c : ι → ℝ) (ψ : Amp N) :
    momentum ℓ a (probe s u c ψ) = probe s u c (momentum ℓ a ψ) -
      probe s u (fun i ↦ c i * component ℓ (u i) a) ψ := by
  funext x
  simp only [probe,momentum,move,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.sub_apply,component_add,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

theorem odd_cross (hf : Regular ℓ ψ) (he : reflect ψ = ψ) (a : Axis N) (w : Config N) :
    2 * dot (momentum ℓ a ψ) (move w ψ) = -component ℓ w a * dot ψ (move w ψ) := by
  have he' (x) : ψ (-x) = ψ x := congrFun he x
  let F (x : Config N) := momentum ℓ a ψ x * move w ψ x
  have hs : Summable F := product_summable (hf.momentum a).1 (hf.domain.move w).1
  have hv : Summable (fun x ↦ F (-(x+w))) :=
    shift_series (show Summable (fun x ↦ F (-x)) from (Equiv.neg _).summable_iff.mpr hs) _
  have ht : ∑' x, F (-(x+w)) = ∑' x, F x :=
    (tsum_shift (fun x ↦ F (-x)) w).trans (tsum_neg F)
  rw [dot_eq,dot_eq,two_mul,← tsum_mul_left]
  change (∑' x, F x) + (∑' x, F x) = _
  conv_lhs => rhs; rw [← ht]
  rw [← hs.tsum_add hv]
  refine tsum_congr fun x ↦ ?_
  have hx : -(x+w)+w = -x := by abel
  simp only [F,momentum,move,hx,he',component,Pi.neg_apply,Pi.add_apply,Int.cast_neg,Int.cast_add]
  ring

variable {b : Box} {f : Amp b.N}

theorem Ground.probe_cross (h : Ground b f) (s : Finset ι) (u : ι → Config b.N)
    (c : ι → ℝ) (a : Axis b.N) :
    (∑ i ∈ s, ∑ j ∈ s, c i*c j * component b.side (u j - u i) a ^ 2 *
      dot (move (u i) f) (move (u j) f)) =
    -4 * dot (probe s u c (momentum b.side a f))
      (probe s u (fun i ↦ c i * component b.side (u i) a) f) := by
  let F (i j : ι) := c i * (c j * component b.side (u j) a) *
    dot (move (u i) (momentum b.side a f)) (move (u j) f)
  have ht : (-4:ℝ) * (∑ i ∈ s, ∑ j ∈ s, F i j) =
      ∑ i ∈ s, ∑ j ∈ s, -2 * (F i j + F j i) := by
    simp only [← mul_sum,sum_add_distrib]
    rw [sum_comm (f := fun i j ↦ F j i)]
    ring
  rw [probe_mixed (h.eigen.regular.momentum a) h.1 s,ht]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  have hh (x y : Config b.N) :
      2 * dot (move x (momentum b.side a f)) (move y f) =
        -component b.side (y-x) a * dot (move x f) (move y f) := by
    rw [dot_move,dot_move,odd_cross h.eigen.regular h.even]
  have h1 := hh (u i) (u j)
  have h2 := hh (u j) (u i)
  rw [dot_swap (move (u j) f),component_sub] at h2
  rw [component_sub] at h1 ⊢
  unfold F
  linear_combination c i * c j * component b.side (u j) a * h1 +
    c i * c j * component b.side (u i) a * h2

end CoulombBEC
