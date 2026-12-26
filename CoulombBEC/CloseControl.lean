module

public import CoulombBEC.CloseFlow

/-!
# Unconditional derivative bounds for the displacement used in the weak equation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

namespace SmallBand
variable (h : SmallBand b.side δ ε p)
include h

theorem part_weights (ha : Isolated b.side (ε/2) i j X) (hd : sep b.side i j X ≤ δ)
    (a : Three) :
    let x := pairScale b X (i,j) ha.pos
    let C := flowConstant * pairFactor b * energy b.side p * x.r^2
    x.size 4 (flowPart b δ ε p i j a) ≤ C ∧
      ∀ l : Axis b.N, x.mark l 4 (flowPart b δ ε p i j a) ≤ C * influence b.side X (i,j) l.1 := by
  let x := pairScale b X (i,j) ha.pos
  have hr : x.r = sep x.side i j x.pos := rfl
  have ht : x.r < x.side/8 := hd.trans_lt h.strict
  have hu : x.r * radius x.side p ≤ 1 :=
    (mul_le_mul_of_nonneg_right hd (radius_nonneg _ _)).trans h.phase
  have hv := PairWeights.drift h.toCutBand hr ht p a 4
  have hm := (((PairWeights.phase hu i j 4).mul hv.cplx).scale (flowUnit b)).masked ha hr
  have he : (2:ℝ)^4 * (‖flowUnit b‖ * (2^4 * (3^4 *
      (driftBudget 4 * energy x.side p * x.r^2))) * maskBudget 4) ≤
      flowConstant * pairFactor b * energy b.side p * x.r^2 := by
    rw [norm_flowUnit,show x.side = b.side from rfl]
    unfold flowConstant
    have hh := mul_nonneg (mul_nonneg (pairFactor_pos b).le (energy_nonneg b.side p)) (sq_nonneg x.r)
    linear_combination hh
  exact ⟨hm.1.trans he,fun l ↦ (hm.2 l).trans
    (mul_le_mul_of_nonneg_right he (influence_nn b.side_pos X (i,j) l.1))⟩

theorem local_pairs : LocalPairs b (ε/2) δ (flowScale b p) (closeFlow b δ ε p) := by
  refine ⟨h.flow_smooth,?_,h.flow_off⟩
  intro X e he hr
  obtain ⟨i,j⟩ := e
  obtain ⟨ha,hd⟩ := nearSet_family _ _ _ _ _ he
  exact opposite_weights (x := pairScale b X (i,j) hr) (i := i) (j := j)
    (C := flowConstant * pairFactor b * energy b.side p) ha (h.part_smooth i j)
    (fun a ↦ (h.part_weights ha hd a).1) (fun a ↦ (h.part_weights ha hd a).2)

end SmallBand

def closeJet (b : Box) (δ ε : ℝ) (p : Wave) (h : SmallBand b.side δ ε p) :=
  combinePairs b (closeFlow b δ ε p) h.flow_smooth

theorem WaveFrame.close_kinetic {ψ : Amp b.N} (A : WaveFrame b.side ψ)
    (h : Ground b ψ) (hl : 1 ≤ b.side) {P : ℝ}
    (hp : 1 ≤ P) (hd : P^7 ≤ b.density) (hr : 0 < R) (hs : R < b.side/4)
    (hb : SmallBand b.side δ ε p) (hδ : δ ≤ R) (hn : p ≠ 0) :
    IntBudget volume (fun X ↦ ∑ a, ‖A.kineticField (closeJet b δ ε p hb) a X‖^2)
      ((3*flowScale b p*1536) * (48*flowScale b p*(b.N * kineticExpense b.density R P))) :=
  A.kinetic_budget h hl hp hd hr hs hb.local_pairs hδ (flowScale_pos b hn)

end CoulombBEC
