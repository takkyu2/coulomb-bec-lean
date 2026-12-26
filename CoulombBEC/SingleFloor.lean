module

public import CoulombBEC.SingleSelection
public import CoulombBEC.PairPlacement
public import CoulombBEC.TestGap

/-!
# Variational placement with arbitrary smooth marked intensities
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box}
    {M : Fin b.N → Torus b.N → ℝ} {R : Fin b.N → Torus b.N → J → ℝ}
    {U : Site → ℝ} {D : J → Site → ℂ} {E c : ℝ}
    {X : Torus b.N} {W : Torus b.N → ℝ}

def markedChoice {N : ℕ} (M : Fin N → Torus N → ℝ) (R : Fin N → Torus N → J → ℝ)
    (i : Fin N) := singleMove (M i) (R i)

def markedTicket {N : ℕ} (M : Fin N → Torus N → ℝ) (R : Fin N → Torus N → J → ℝ)
    (X : Torus N) (i : Fin N) := localMotion 0 (M i X) (R i X)

def markExpense {N : ℕ} (ℓ c : ℝ) (M : Fin N → Torus N → ℝ)
    (R : Fin N → Torus N → J → ℝ) (X : Torus N) :=
  ∑ i, (3 * realDir ℓ (M i) X +
    (c + 2 * ∑ y, realDir ℓ (fun Y ↦ R i Y y) X) * M i X^2)

theorem single_pay (hb : ∀ i, ∑ y, R i X y^2 = 1) (c : ℝ) :
    ∑ i, ∑ v, relocationFee c v * markedTicket M R X i v = ∑ i, c * M i X^2 := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [markedTicket,Fintype.sum_option,Fintype.sum_sum_type,localMotion,
    relocationFee,Option.elim,moveFactor,zero_mul,show (0:ℝ)^2 = 0 by norm_num,zero_add,sum_const_zero,add_zero,one_mul,← mul_sum,hb,mul_one]

theorem Bottom.single_floor (h : Bottom b E) (hu : SiteKernel b U (green b.side))
    (he : ∀ z, U (-z) = U z) (hL : ∀ y, SiteTrial b.side c (D y))
    (hm : ∀ i, BoxSmooth b.side (M i)) (hr : ∀ i y, BoxSmooth b.side (fun X ↦ R i X y))
    (ha : ∀ i X, M i X^2 ≤ 1/2) (hb : ∀ i X, ∑ y, R i X y^2 = 1)
    (hw : Integrable W volume)
    (hc : ∀ᵐ X, markExpense b.side c M R X + (4*b.density)⁻¹ *
      rowInteraction (cloudPair D U X) (markedTicket M R X) (markedTicket M R X) ≤ W X) :
    TestFloor b.side E W := by
  have h0 := (h.test_floor hu).random_place (A:=markedChoice M R) (twins_trial hL)
    (hu.real_lp.integrable (by norm_num)) he
    (fun i ↦ single_choice (hm i) (hr i) (ha i) (hb i))
  refine h0.mono_ae b.side_pos hw ?_
  filter_upwards [hc] with X hx
  have hp : choiceLaw (markedChoice M R) X = markedTicket M R X := by
    funext i v
    exact single_draw (ha i X) v
  rw [placing,hp,placementPrice,single_pay (fun i ↦ hb i X),← add_assoc]
  refine le_trans (add_le_add ?_ (le_refl _)) hx
  rw [markExpense,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  exact (add_le_add (single_price b.side_pos (hm i) (hr i) (ha i X) (hb i X))
    le_rfl).trans_eq (by ring)

end CoulombBEC
