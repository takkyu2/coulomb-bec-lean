module

public import CoulombBEC.GreenScale

/-!
# Exact comparison of second derivatives at two cutoff radii
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R : ℝ} {i j : Fin N} {u : Wave → ℝ}
variable {b : Box} {δ : ℝ}

theorem Rapid.end_jet (h : Rapid ℓ u) (hn : i ≠ j) (a : Three) :
    AxisJet ℓ (i,a) (pairSeries u i j) (pairSeries (diffSymbol ℓ a u) i j) := by
  simpa only [pairSign,ite_true,ite_eq_right hn,sub_zero,Complex.ofReal_one,one_smul] using
    h.jet i j (i,a)

def bandHessian (ℓ R δ : ℝ) (i j : Fin N) (c a : Three) :=
  pD ℓ (i,a) (forceAxis ℓ R δ i j c)

theorem CutBand.gradient_change (h : CutBand b.side R δ) (hn : i ≠ j) (c : Three) :
    smoothBond b.side δ i j c = smoothBond b.side R i j c +
      shellCoeff • forceAxis b.side R δ i j c := by
  have he := (far_rapid h.side h.small).end_jet hn c
  have hr := (far_rapid h.side h.pos).end_jet hn c
  have hg := (h.smooth i j).cplx.jet h.side (i,c)
  have hd := ((hr.add (hg.smul shellCoeff)).add
    (AxisJet.const _ _ (constantSplit b.side R δ))).pD_eq
  rw [← h.split_change hn,he.pD_eq,add_zero] at hd
  exact hd

theorem CutBand.hessian_change (h : CutBand b.side R δ) (hn : i ≠ j)
    (c a : Three) (X : Torus N) :
    farHessian b.side δ c a (relativeSite i j X) =
      farHessian b.side R c a (relativeSite i j X) +
      shellCoeff * bandHessian b.side R δ i j c a X := by
  rw [← smoothBond_hessian h.side h.small hn,← smoothBond_hessian h.side h.pos hn,
    h.gradient_change hn]
  have hr := (smoothBond_valid h.side h.pos).2.2 hn c (i,a)
  have hg := ((h.smooth i j).cplx.p (i,c)).jet h.side (i,a)
  have hh := (hr.add (hg.smul shellCoeff)).pD_eq
  unfold forceAxis at *
  rw [hh]
  rfl

end CoulombBEC
