module

public import CoulombBEC.Clipped

/-!
# Optimizing the gauge current over bounded fields
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G P Q U : FieldFn N} {p q v w : Amp N}

theorem optimal_dot (hp : RealWave P p) (hq : RealWave Q q)
    (hv : RealWave (fun X ↦ conj (U X)*G X) v)
    (hw : RealWave (fun X ↦ U X*F X) w)
    (n : ℕ) (hu : ∀ X, U X = clipField n (optimal (F X) (G X) (P X) (Q X))) :
    dot p v + dot q w = mass w := by
  have ha : Integrable (fun X ↦ conj (P X)*(conj (U X)*G X)) volume :=
    (conjugate_lp hp.lp).integrable_mul hv.lp
  have hb : Integrable (fun X ↦ conj (Q X)*(U X*F X)) volume :=
    (conjugate_lp hq.lp).integrable_mul hw.lp
  rw [← hw.mass_eq,normSq]
  have ht := integral_re (ha.add hb)
  simp only [Pi.add_apply] at ht
  rw [integral_add ha hb,hp.integral_dot hv,hq.integral_dot hw] at ht
  change _ = (↑(dot p v) + ↑(dot q w) : ℂ).re at ht
  rw [Complex.add_re,Complex.ofReal_re,Complex.ofReal_re] at ht
  rw [← ht]
  refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
  simp only [hu X]
  exact optimal_identity _ _ _ _ _

variable {b : Box} {ψ z : Amp b.N} {A B : FieldFn b.N} {D J : Axis b.N → FieldFn b.N}

theorem Ground.clipped_bound (h : Ground b ψ) (hz : Domain b.side z)
    (ha : RealWave A ψ) (hb : RealWave B z)
    (hd : ∀ i, RealWave (D i) (momentum b.side i ψ))
    (hj : ∀ i, RealWave (J i) (momentum b.side i z)) (n : ℕ) :
    ∑ i, normSq (fun X ↦ clipField n (optimal (A X) (B X) (D i X) (J i X)) * A X) ≤
      shiftForm b.side (form b.side ψ) z z := by
  let U := fun i X ↦ clipField n (optimal (A X) (B X) (D i X) (J i X))
  have hu (i) : RealCoeffs (U i) :=
    (ha.reality.optimalField hb.reality (hd i).reality (hj i).reality).clip n
  have hbnd (i X) : ‖U i X‖ ≤ (n:ℝ) := clipField_bound n _
  let v := fun i ↦ realPart (fc (fun X ↦ conj (U i X) * B X))
  let w := fun i ↦ realPart (fc (fun X ↦ U i X * A X))
  have hv (i) : RealWave (fun X ↦ conj (U i X) * B X) (v i) :=
    (hu i).star.bounded_mul (C := n) (fun X ↦ by simpa using hbnd i X) hb.reality hb.lp
  have hw (i) : RealWave (fun X ↦ U i X * A X) (w i) :=
    (hu i).bounded_mul (hbnd i) ha.reality ha.lp
  have ht := h.wronskian hz ha hb (U := U) (fun i ↦ ⟨_,hbnd i⟩)
    (fun i ↦ (hv i).square) (fun i ↦ (hw i).square) hv hw
  have he : gaugeCurrent b.side ψ z v w = gaugeMass w :=
    sum_congr rfl fun i _ ↦ optimal_dot (hd i) (hj i) (hv i) (hw i) n (fun _ ↦ rfl)
  refine le_trans (b := gaugeMass w) (le_of_eq (sum_congr rfl fun i _ ↦ (hw i).mass_eq)) ?_
  linarith only [ht,he]

end CoulombBEC
