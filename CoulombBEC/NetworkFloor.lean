module

public import CoulombBEC.TapBarrier
public import CoulombBEC.PlacementEnergy
public import CoulombBEC.ShortageTest

/-!
# From finite spatial sampling to a form inequality against the point interaction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {J : Type} [Fintype J] [DecidableEq J] {P : J → J → ℝ}
    {A : Torus b.N → Fin b.N → ℝ} {R : Torus b.N → Fin b.N → J → ℝ}
    {f : J → ℝ} {X : Torus b.N} {W : Torus b.N → Fin b.N → Fin b.N → ℝ}
    {U : Site → ℝ} {D : J → Site → ℂ} {L c C γ B δ u : ℝ}
variable {μ χ : J → ℝ} {Y : Torus b.N → Fin b.N → ℝ} {Z : Torus b.N → ℝ}
    {β T E : ℝ}

theorem TapFamily.network_floor (n : TapFamily b.side P f A R) (hb : Bottom b E)
    (hd : 1 ≤ b.density) (hp : 0 < B) (hk : 0 ≤ C) (hw : ∀ X i j, 0 ≤ W X i j)
    (hL : ∀ y, SiteTrial b.side c (D y)) (hu : SiteKernel b U (green b.side))
    (he : ∀ z, U (-z) = U z)
    (hU : 0 < u) (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (ha : ∀ X i, u ≤ A X i^2 * (1+δ/b.density*closeWeight (W X) i))
    (hm : ∀ X i, realDir b.side (fun Y ↦ A Y i) X ≤
      δ/b.density*C*closeWeight (W X) i * A X i^2)
    (hs : 4 * allocationRate (2*B) L * δ * C + 2*C*(δ/u) ≤ γ*moveFactor L)
    (hr : ∀ X, cloudControl b.side P f R X B)
    (hc : ∀ X, RowControl P (cloudRow D U X) (R X) (nodeAt P f A R X) C b.density (Z X))
    (hg : ∀ᵐ X, ∀ i j, i ≠ j → draw (R X i) (fun v ↦ cloudPair D U X i j v none) ≤
      U (relativeSite i j X) + (C/b.volume-γ*W X i j))
    (hv : ∀ᵐ X, ∀ i j, i ≠ j → ∀ v, draw (R X j) (cloudPair D U X i j v) ≤
      cloudPair D U X i j v none + C/b.volume)
    (hχ : ∀ y, χ y * f y = f y) (hpos : ∀ y, 0 ≤ χ y)
    (hcut : ∀ y, networkL P χ y + f y ≤ β * μ y)
    (hY : ∀ X i, A X i^2 * tapValue (R X) χ i ≤ Y X i)
    (hC : Continuous (fun X ↦ ∑ i, Y X i))
    (hsum : ∀ X, T * (β * ∑ y, μ y * nodeAt P f A R X y) ≤ b.volume/2 * Z X)
    (hT : 1 + drawTax C B c L u ≤ T) (htax : 0 ≤ drawTax C B c L u) :
    TestFloor b.side E (pairPotential b U - fun X ↦ (∑ y, f y) - T * ∑ i, Y X i) := by
  have hi := hu.real_lp.integrable (by norm_num)
  have h0 := (hb.test_floor hu).random_place (twins_trial hL) hi he (n.valid ht)
  refine h0.mono_ae b.side_pos (hu.integrable.sub
    (cont_int (continuous_const.sub (continuous_const.mul hC)))) ?_
  filter_upwards [hg,hv] with X hx hy
  refine (n.place_cost (b:=b) hd hp hk (hw X) hL hi he hU ht (ha X) (hm X) hs (hr X)
    (hc X) hx hy).trans (sub_le_sub_left ?_ _)
  have ha' := (n.net X).barrier hχ hcut (hY X) hpos
  have hn : 0 ≤ ∑ y, f y := sum_nonneg fun y _ ↦ (n.net X).source y
  have ht' : 0 ≤ T := by linarith only [hT,htax]
  unfold nodeAt at hsum ⊢
  linarith only [mul_le_mul_of_nonneg_left ha' ht',hsum X,
    mul_le_mul_of_nonneg_right hT hn,mul_le_mul_of_nonneg_left (n.net X).cap_total htax]

end CoulombBEC
