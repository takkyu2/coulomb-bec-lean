module

public import CoulombBEC.PocketCover
public import CoulombBEC.MarkedSites

/-!
# A finite list of witnesses for all local failures
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {L R : ℝ} {z : Q → Site}
    {ψ : Amp b.N} {F : FieldFn b.N} {p : Pricing} {t w : Finset Space}

abbrev Alert (w t : Finset Space) := Option (w × Option t)

def fieldAlert (p : Pricing) (b : Box) (R L : ℝ) (w t : Finset Space) (z : Site) :
    Alert w t → Torus b.N → Prop
  | none => fun X ↦ localHits b R z X ≤ deficitRate p R*b.density
  | some (y,none) => fun X ↦ massLevel p L ≤ localDensity b (z + shiftBy b.side y) X
  | some (y,some v) => LargeProbe p b L (probePart p R w) (z + shiftBy b.side y) v

def fixedRate (p : Pricing) (R : ℝ) (w : Finset Space) :=
  min (2*deficitRate p R) (min 2 (2*surveyFraction (probePart p R w)))

theorem fixedRate_pos (hr : 0 < R) (hw : ProbeCover R w) (p : Pricing) :
    0 < fixedRate p R w :=
  lt_min (mul_pos zero_lt_two (deficitRate_pos p hr))
    (lt_min zero_lt_two (mul_pos zero_lt_two (surveyFraction_pos (hw.part_pos hr p))))

theorem lower_exponent {a c d : ℝ} {n : ℕ} (h : a ≤ c) (hd : 0 ≤ d) :
    Real.exp (-(c*d*n)) ≤ Real.exp (-(a*d*n)) :=
  Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h hd) (by positivity)))

theorem Ground.alerts (h : Ground b ψ) (hF : RealWave F ψ)
    (hp : OuterScale p R) (hl : R < b.side/2) (hd : 1 ≤ b.density)
    (hz : WideSites b.side R z) (hw : ProbeCover R w) (hn : ProbeNet t)
    (ha : AreaCount b.side L z) (j : Alert w t) (s : Finset Q) (hs : s.Nonempty) :
    (positionLaw F).real {X | ∀ q ∈ s, fieldAlert p b R L w t (z q) j X} ≤
      Real.exp (-(fixedRate p R w*b.density*s.card)) := by
  have hl' := hp.size.trans_lt hl
  have hr : 0 < R := by linarith only [hp.size]
  have : Nonempty s := by obtain ⟨q,hq⟩ := hs;exact ⟨⟨q,hq⟩⟩
  rcases j with _ | ⟨y,_|v⟩
  · exact (h.sparse_sites hF hp hd hl hz hs).trans
      (lower_exponent (min_le_left ..) b.density_pos.le)
  · have he := h.dense_sites hF p hl' hd (ha.sub s (shiftBy b.side y))
    rw [Fintype.card_coe] at he
    rw [subtype_event s (fun q ↦ fieldAlert p b R L w t (z q) _)]
    exact he.trans (lower_exponent ((min_le_right ..).trans (min_le_left ..)) b.density_pos.le)
  have he := h.marked_sites hF p hl' hd (hz.apart hp.size s (shiftBy b.side y))
    (ha.sub s _) (hw.part_pos hr p) (hn.size v v.property)
  rw [Fintype.card_coe] at he
  rw [subtype_event s (fun q ↦ fieldAlert p b R L w t (z q) _)]
  exact he.trans (lower_exponent ((min_le_right ..).trans (min_le_right ..)) b.density_pos.le)

end CoulombBEC
