module

public import CoulombBEC.MeanPrice

/-!
# Lower action bounds and upper means give a two-sided partition comparison
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Ω : Type} [Fintype Ω] {μ f g : Ω → ℝ} {c d : ℝ}

structure Paid (μ f : Ω → ℝ) (c : ℝ) : Prop where
  lower : ∀ x, μ x ≠ 0 → -c ≤ f x
  upper : MeanBound μ f c

namespace Paid

theorem add (hf : Paid μ f c) (hg : Paid μ g d) :
    Paid μ (fun x ↦ f x + g x) (c+d) := by
  refine ⟨fun x hx ↦ ?_,hf.upper.add hg.upper⟩
  linarith only [hf.lower x hx,hg.lower x hx]

theorem total {ι : Type} {G : ι → Ω → ℝ} {C : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Paid μ (G i) (C i)) :
    Paid μ (fun x ↦ ∑ i ∈ s, G i x) (∑ i ∈ s, C i) := by
  refine ⟨fun x hx ↦ ?_,MeanBound.total s (fun i hi ↦ (h i hi).upper)⟩
  rw [← sum_neg_distrib]
  exact sum_le_sum fun i hi ↦ (h i hi).lower x hx

theorem divide (hf : Paid μ f c) (hd : 0 < d) :
    Paid μ (fun x ↦ f x / d) (c/d) := by
  refine ⟨fun x hx ↦ ?_,hf.upper.divide hd⟩
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (hf.lower x hx) hd.le

theorem mass (hf : Paid μ f c) (hm : ∀ x, 0 ≤ μ x) :
    exp (-c) * (𝔼 x, μ x) ≤ (𝔼 x, μ x * exp (-f x)) ∧
      (𝔼 x, μ x * exp (-f x)) ≤ exp c * (𝔼 x, μ x) := by
  refine ⟨hf.upper.exp_low hm,MeanBound.everywhere hm (f:=fun x ↦ exp (-f x)) ?_⟩
  exact fun x hx ↦ exp_le_exp.mpr (neg_le.mp (hf.lower x hx))

theorem widen (hf : Paid μ f c) (hm : ∀ x, 0 ≤ μ x) (h : c ≤ d) :
    Paid μ f d :=
  ⟨fun x hx ↦ (neg_le_neg h).trans (hf.lower x hx),hf.upper.widen hm h⟩

end Paid

end CoulombBEC
