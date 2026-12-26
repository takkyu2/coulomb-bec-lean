module

public import CoulombBEC.BondSum

/-!
# Termwise physical differentiation of the smooth periodic part
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}

def Rapid (ℓ : ℝ) (u : Wave → ℝ) := ∀ m : ℕ, Summable fun q ↦ energy ℓ q ^ m * u q

def diffSymbol (ℓ : ℝ) (a : Three) (u : Wave → ℝ) (q : Wave) :=
  waveCoord ℓ q a * u q

def pairSeries (u : Wave → ℝ) (i j : Fin N) : FieldFn N :=
  siteSeries u ∘ relativeSite i j

theorem pairSeries_local (u : Wave → ℝ) (i j : Fin N) :
    PairLocal i j (pairSeries u i j) := fun _ _ h ↦ congrArg (siteSeries u) h

theorem component_bond (ℓ : ℝ) (i j : Fin N) (q : Wave) (a : Axis N) :
    component ℓ (transfer i j q) a = pairSign i j a.1 * waveCoord ℓ q a.2 := by
  rw [transfer,component_sub,kick_coord,kick_coord,pairSign]
  split <;> split <;> ring

theorem pairSeries_sum (h : Summable u) (i j : Fin N) (X : Torus N) :
    HasSum (fun q ↦ (u q:ℂ) * character (transfer i j q) X) (pairSeries u i j X) := by
  simp only [character_transfer]
  exact siteSeries_sum h _

theorem pairSeries_bdd (h : Summable u) (i j : Fin N) : BoundedWave (pairSeries u i j) := by
  have hh : Continuous (pairSeries u i j) := (siteSeries_cont h).comp
    ((show Continuous (fun X : Torus N ↦ site X i) by unfold site; fun_prop).sub
      (show Continuous (fun X : Torus N ↦ site X j) by unfold site; fun_prop))
  exact ⟨hh.aestronglyMeasurable,(HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hh⟩

namespace Rapid
variable (h : Rapid ℓ u)
include h

theorem sum : Summable u := by simpa using h 0

theorem diff (a : Three) : Rapid ℓ (diffSymbol ℓ a u) := by
  intro m
  refine Summable.of_abs ((h m).abs.add (h (m+1)).abs |>.of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun q ↦ ?_)
  have he := energy_nonneg ℓ q
  have hk : |waveCoord ℓ q a| ≤ 1 + energy ℓ q :=
    (waveCoord_le _ _ _).trans (by unfold energy; nlinarith [sq_nonneg (radius ℓ q-1)])
  simp only [diffSymbol,abs_mul,abs_of_nonneg (pow_nonneg he _)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) (pow_nonneg he m)).trans_eq ?_
  ring

theorem jet (i j : Fin N) (a : Axis N) :
    AxisJet ℓ a (pairSeries u i j)
      ((pairSign i j a.1:ℂ) • pairSeries (diffSymbol ℓ a.2 u) i j) := by
  let w := diffSymbol ℓ a.2 u
  let r := pairSign i j a.1
  have hw : Summable w := (h.diff a.2).sum
  refine AxisJet.mk' (pairSeries_bdd h.sum i j) ((pairSeries_bdd hw i j).smul _) ?_
  intro X t
  let Z (q) (s) := character (transfer i j q) (X+displacement ℓ s a)
  let f (q) (s) := (u q:ℂ) * Z q s
  let g (q) (s) := (Complex.I * (r:ℂ)) * ((w q:ℂ) * Z q s)
  have hd (q) (s) : HasDerivAt (f q) (g q s) s := by
    have hy := ((AxisJet.phase ℓ a (transfer i j q)).diff X s).const_mul (u q:ℂ)
    refine hy.congr_deriv ?_
    simp only [g,Z,w,diffSymbol,r,Pi.smul_apply,smul_eq_mul,component_bond,Complex.ofReal_mul]
    ring
  have hb (q) (s) : ‖g q s‖ ≤ |r| * |w q| := by
    simp [g,Z,character_norm]
  have h₀ : Summable (fun q ↦ f q 0) := (pairSeries_sum h.sum i j _).summable
  have hh := hasDerivAt_tsum (hw.abs.mul_left |r|) hd hb h₀ t
  have ha (s : ℝ) : (∑' q, f q s) = pairSeries u i j (X+displacement ℓ s a) :=
    (pairSeries_sum h.sum _ _ _).tsum_eq
  have he : (∑' q, g q t) = Complex.I *
      ((pairSign i j a.1:ℂ) • pairSeries w i j) (X+displacement ℓ t a) := by
    rw [Pi.smul_apply,smul_eq_mul,← mul_assoc]
    exact ((pairSeries_sum hw _ _ _).mul_left (Complex.I * (r:ℂ))).tsum_eq
  simpa only [ha,he] using hh

end Rapid

end CoulombBEC
