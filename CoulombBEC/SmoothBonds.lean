module

public import CoulombBEC.RelativeSeries

/-!
# Real periodic pair potentials, their odd forces and their even second derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}

theorem wave_reflect (q : Wave) (z : Site) : waveFn q (-z) = waveFn (-q) z := by
  simpa only [zero_sub,wave_at_zero,one_mul,wave_neg] using wave_difference q 0 z

theorem siteSeries_reflect (u : Wave → ℝ) (z : Site) :
    siteSeries u (-z) = siteSeries (fun q ↦ u (-q)) z := by
  rw [siteSeries,← (Equiv.neg Wave).tsum_eq]
  simp only [siteSeries,Equiv.neg_apply,wave_reflect,neg_neg]

theorem pairSeries_reverse (u : Wave → ℝ) (i j : Fin N) :
    pairSeries u j i = pairSeries (fun q ↦ u (-q)) i j := by
  funext X
  rw [pairSeries,Function.comp_apply,relativeSite,← neg_sub,siteSeries_reflect]
  rfl

theorem pairSeries_odd (h : ∀ q, u (-q) = -u q) (i j : Fin N) :
    pairSeries u j i = -pairSeries u i j := by
  rw [pairSeries_reverse]
  funext X
  simp only [h,pairSeries,Function.comp_apply,siteSeries,Complex.ofReal_neg,neg_mul,
    Pi.neg_apply]
  let f (q : Wave) := (u q:ℂ) * waveFn q (relativeSite i j X)
  have ht : (∑' q, (-1:ℂ)*f q) = (-1:ℂ) * ∑' q, f q := tsum_mul_left
  simpa only [f,neg_one_mul] using ht

def farSymbol (ℓ R : ℝ) (q : Wave) := longSymbol ℓ R q / ℓ^3

theorem far_rapid (hl : 0 < ℓ) (hr : 0 < R) : Rapid ℓ (farSymbol ℓ R) := by
  intro m
  simpa only [farSymbol,← mul_div_assoc] using (longSymbol_weighted hl hr m).div_const (ℓ^3)

theorem far_even (ℓ R : ℝ) (q : Wave) : farSymbol ℓ R (-q) = farSymbol ℓ R q := by
  simp [farSymbol]

theorem waveCoord_neg (ℓ : ℝ) (q : Wave) (a : Three) :
    waveCoord ℓ (-q) a = -waveCoord ℓ q a := by simp [waveCoord]

theorem far_odd (ℓ R : ℝ) (a : Three) (q : Wave) :
    diffSymbol ℓ a (farSymbol ℓ R) (-q) = -diffSymbol ℓ a (farSymbol ℓ R) q := by
  simp only [diffSymbol,far_even,waveCoord_neg,neg_mul]

def smoothBond (ℓ R : ℝ) {N : ℕ} : BondArray N :=
  fun i j c ↦ pairSeries (diffSymbol ℓ c (farSymbol ℓ R)) i j

def farHessian (ℓ R : ℝ) (c a : Three) :=
  siteSeries (diffSymbol ℓ a (diffSymbol ℓ c (farSymbol ℓ R)))

theorem smoothBond_zero (ℓ R : ℝ) (i : Fin N) (c : Three) : smoothBond ℓ R i i c = 0 := by
  have he := pairSeries_odd (far_odd ℓ R c) i i
  funext X
  have hv := congrFun he X
  change smoothBond ℓ R i i c X = -smoothBond ℓ R i i c X at hv
  rw [Pi.zero_apply]
  linear_combination (1/2) * hv

theorem smoothBond_valid (hl : 0 < ℓ) (hr : 0 < R) :
    SymmetricForce ℓ (smoothBond ℓ R (N:=N)) := by
  refine ⟨fun _ _ _ ↦ pairSeries_local _ _ _,fun i j _ c ↦ pairSeries_odd (far_odd ℓ R c) i j,?_⟩
  intro i j _ c a
  have hh := ((far_rapid hl hr).diff c).jet i j a
  rw [smoothBond,hh.pD_eq]
  exact hh

theorem smoothBond_hessian (hl : 0 < ℓ) (hr : 0 < R) (hn : i ≠ j) (c a : Three)
    (X : Torus N) : pD ℓ (i,a) (smoothBond ℓ R i j c) X =
      farHessian ℓ R c a (relativeSite i j X) := by
  rw [smoothBond,(((far_rapid hl hr).diff c).jet i j (i,a)).pD_eq]
  simp only [pairSign,ite_true,ite_eq_right hn,sub_zero,Complex.ofReal_one,one_smul]
  rfl

end CoulombBEC
