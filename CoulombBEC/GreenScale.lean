module

public import CoulombBEC.PeriodicForce

/-!
# Changing the split radius of the periodic Green potential without a contact term
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}
variable {b : Box} {U V : Site → ℝ} {a : Wave → ℝ} {δ : ℝ}

theorem SiteKernel.same_pair (hu : SiteKernel b U a) (hv : SiteKernel b V a) (hn : i ≠ j) :
    (fun X ↦ (U (relativeSite i j X):ℂ)) =ᵐ[volume]
      (fun X ↦ (V (relativeSite i j X):ℂ)) := by
  apply fc_unique (hu.lp.comp_measurePreserving (relativeSite_preserving hn))
    (hv.lp.comp_measurePreserving (relativeSite_preserving hn))
  funext k
  by_cases he : k = transfer i j (k i)
  · rw [he,fc_relative hn hu.lp,fc_relative hn hv.lp,hu.symbol,hv.symbol]
  exact (not_ne_iff.mp fun h ↦ he (fc_relative_support hn h)).trans
    (not_ne_iff.mp fun h ↦ he (fc_relative_support hn h)).symm

theorem pairSeries_cont (hu : Summable u) (i j : Fin N) :
    Continuous (pairSeries u i j) := by
  refine (siteSeries_cont hu).comp ?_
  unfold relativeSite site
  fun_prop

def shellCoeff : ℂ := ↑(1/(4 * Real.pi):ℝ)

def constantSplit (ℓ R δ : ℝ) : ℂ :=
  ↑((∫ z, siteCore ℓ δ z) - ∫ z, siteCore ℓ R z)

theorem CutBand.split_change (h : CutBand b.side R δ) (hn : i ≠ j) :
    pairSeries (farSymbol b.side δ) i j =
      pairSeries (farSymbol b.side R) i j +
        shellCoeff • complexifyField (bandGreen b.side R δ i j) + (fun _ ↦ constantSplit b.side R δ) := by
  have hh := (green_kernel (b:=b) h.small (by linarith [h.ordered,h.inside,h.side])).same_pair
    (green_kernel h.pos (by linarith [h.inside,h.side])) hn
  have ha := pairSeries_cont (far_rapid h.side h.small).sum i j
  have hc := pairSeries_cont (far_rapid h.side h.pos).sum i j
  have hd := (h.smooth i j).cplx.cont h.side
  refine (Continuous.ae_eq_iff_eq volume ha ((hc.add (continuous_const.smul hd)).add
    continuous_const)).mp ?_
  filter_upwards [hh] with X hx
  have he (r) (hr : 0 < r) : (longKernel b.side r (relativeSite i j X):ℂ) =
      pairSeries (farSymbol b.side r) i j X := congrFun (longKernel_series h.side hr) _
  simp only [Pi.add_apply,smul_eq_mul,Pi.mul_apply,← he δ h.small,← he R h.pos]
  simp only [greenKernel,Complex.ofReal_add,centeredCore,Complex.ofReal_sub] at hx
  unfold shellCoeff constantSplit
  simp only [complexifyField,bandGreen,sep]
  unfold siteCore radQuot at hx ⊢
  push_cast at hx ⊢
  linear_combination hx

end CoulombBEC
