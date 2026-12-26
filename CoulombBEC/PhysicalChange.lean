module

public import CoulombBEC.PlaneExpansion

/-!
# Representation of the unsmoothed short distance source by position matrix elements
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {f g : Amp b.N} {R : ℝ}

theorem short_interaction (hr : 0 < R) (hs : R < b.side/2)
    (hf : Regular b.side f) (hg : Square g) :
    HasSum (fun q ↦ shortCoefficient b.side R q * pairs f g q / (4 * b.N))
      (interaction (shortCoefficient b.side R) f g) := by
  have ha := Summable.of_abs (regular_summable hf hg)
  have hb := smooth_summable ha hr b.side
  have hh : Summable fun q ↦ shortCoefficient b.side R q * pairs f g q := by
    refine (ha.sub hb).congr fun q ↦ ?_
    simp only [shortCoefficient_eq b.side_pos hr hs]
    ring
  exact hh.hasSum.div_const _

theorem short_source (hr : 0 < R) (hs : R < b.side/2)
    (hf : Regular b.side f) (hg : Regular b.side g) (p : Wave) :
    radialSource b R p f g =
      4 * (interaction (shortCoefficient b.side R) g (stressOperator b.side p f) -
        interaction (shortCoefficient b.side R) f (stressOperator b.side (-p) g)) +
      gap b f g * (interaction (shortCoefficient b.side R) g (current b.side p f) +
        interaction (shortCoefficient b.side R) f (current b.side (-p) g)) := by
  have hm := ((short_interaction hr hs hg (hf.stress_sq p)).sub
    (short_interaction hr hs hf (hg.stress_sq (-p)))).mul_left 4
  have hn := ((short_interaction hr hs hg (hf.domain.current p)).add
    (short_interaction hr hs hf (hg.domain.current (-p)))).mul_left (gap b f g)
  unfold radialSource
  apply HasSum.tsum_eq
  refine (hm.add hn).congr_fun fun q ↦ ?_
  simp only [radialTransfer,forceProduct,pairs_swap (current b.side p f) g]
  ring

namespace WaveFrame

variable (A : WaveFrame b.side f) (B : WaveFrame b.side g)

def changeValue (p : Wave) (L H : FieldFn b.N) (ω : ℝ) :=
  4 * A.stressChange B p L H + (ω:ℂ) * A.currentChange B p L H

theorem physical_change (hr : 0 < R) (hs : R < b.side/2)
    (hf : Regular b.side f) (hg : Regular b.side g) (p : Wave) :
    (radialSource b R p f g:ℂ) = A.changeValue B p
      (potentialAct b (centeredCore b.side R) B.val)
      (potentialAct b (centeredCore b.side R) A.val) (gap b f g) := by
  have hu := short_kernel (b := b) hr hs
  rw [short_source hr hs hf hg p,changeValue,stressChange,currentChange,
    wavePair_symm (A.stressTotal p),wavePair_symm (A.jetTotal p),
    hu.matrix hg B.base (A.stress_total _),hu.matrix hf A.base (B.stress_total _),
    hu.matrix hg B.base (A.jet_total _),hu.matrix hf A.base (B.jet_total _)]
  simp only [Complex.conj_ofReal,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_ofNat]

end WaveFrame

end CoulombBEC
