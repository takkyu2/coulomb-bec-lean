module

public import CoulombBEC.RayCap

/-!
# Disjoint supports for simultaneous local moves
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {z : Q → Site} {ℓ : ℝ} {N : ℕ}
    {i : Fin N} {x : Site} {q r : Q}

def ApartSites (ℓ : ℝ) (z : Q → Site) : Prop :=
  ∀ q r, q ≠ r → 1 < siteRadius ℓ (z q-z r)

def AtPocket (ℓ : ℝ) (x y : Site) : Prop := siteRadius ℓ (x-y) ≤ 1/4

omit [Fintype Q] in
theorem ApartSites.one (h : ApartSites ℓ z) (hl : 0 < ℓ)
    (hq : AtPocket ℓ x (z q)) (hr : AtPocket ℓ x (z r)) : q = r := by
  by_contra hn
  have he := siteRadius_sub hl (z q) (z r) x
  rw [radius_flip ℓ _ x,radius_flip ℓ (z r) x] at he
  unfold AtPocket at hq hr
  linarith only [hq,hr,he,h q r hn]

theorem ApartSites.take (h : ApartSites ℓ z) (hl : 0 < ℓ) (hq : AtPocket ℓ x (z q))
    {g : Q → ℝ} (hg : ∀ r, ¬ AtPocket ℓ x (z r) → g r = 0) : ∑ r, g r = g q :=
  sum_eq_single_of_mem q (mem_univ _) fun r _ hr ↦ hg r fun hx ↦ hr (h.one hl hx hq)

theorem ApartSites.squares (h : ApartSites ℓ z) (hl : 0 < ℓ) {g : Q → ℝ}
    (hg : ∀ r, ¬ AtPocket ℓ x (z r) → g r = 0) : (∑ r, g r)^2 = ∑ r, g r ^ 2 := by
  by_cases he : ∃ r, AtPocket ℓ x (z r)
  · obtain ⟨q,hq⟩ := he
    rw [h.take hl hq hg,h.take hl hq (g:=fun r ↦ (g r)^2)
      (fun r hr ↦ by rw [hg r hr]; norm_num)]
  push Not at he
  simp [fun r ↦ hg r (he r)]

theorem off_axis {V : Torus N → ℝ} {y : Site} {X : Torus N}
    (hv : ∀ Y, ¬ AtPocket ℓ (site Y i) y → V Y = 0)
    (hx : ¬ AtPocket ℓ (site X i) y) (a : Axis N) : axisD ℓ a V X = 0 := by
  have hc : Continuous (fun Y ↦ siteRadius ℓ (site Y i - y)) :=
    (siteRadius_cont ℓ).comp ((continuous_site i).sub continuous_const)
  have he : V =ᶠ[𝓝 X] fun _ ↦ (0:ℝ) := by
    filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds (lt_of_not_ge hx))]
      with Y hY using hv Y (not_le.mpr hY)
  rw [(axisD_congr he ℓ a).eq_of_nhds,axisD_const,Pi.zero_apply]

theorem ApartSites.cost (h : ApartSites ℓ z) (hl : 0 < ℓ) {U : Q → Torus N → ℝ}
    (hu : ∀ q, BoxSmooth ℓ (U q)) (hv : ∀ q Y, ¬ AtPocket ℓ (site Y i) (z q) → U q Y = 0)
    (X : Torus N) : realDir ℓ (fun Y ↦ ∑ q, U q Y) X = ∑ q, realDir ℓ (U q) X := by
  unfold realDir
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [BoxSmooth.d_finSum (V:=U) (fun q _ ↦ hu q) hl a X]
  exact h.squares hl (x:=site X i) fun q hq ↦ off_axis (hv q) hq a

theorem pocket_bump_off {y : Site} {X : Torus N} {u : ℝ} (hu : 0 < u) (hs : u ≤ 1/4)
    (hx : ¬ AtPocket ℓ (site X i) y) : sampleBump ℓ u i y X = 0 :=
  cut_zero hu (hs.trans (le_of_not_ge hx))

end CoulombBEC
