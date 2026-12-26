module

public import CoulombBEC.FaceBoundsPath

/-!
# A finite comparison at arbitrary particle number including cutoff tails
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] [Nonempty A] {u v : A → ℝ} {R : Family N A → Prop}
    {M ε L e T : ℝ} {f : Family N A → ℝ} {a : Twins N A} {c d : Tags N A}

theorem Panel.recover (P : Panel R u v f M L e) (hf : Bosonic f)
    (hn : ∀ Y, 0 ≤ f Y) (hs : rms f ≤ 2)
    (B : Bill R u v M (restrict R f) c a d) {p D : ℝ}
    (hp : 1/2 ≤ p) (he : invoice u (restrict R f) d ≤ T)
    (ha : deposited u (restrict R f) a ≤ M*(32*D+2*T))
    (hd : 0 ≤ D) (hD : 128*M*D ≤ e) (hε : 0 < ε) (h : payment M ε e T L)
    (hc : let z := restrict R f
          let r := p⁻¹ • single u v (mark z c)
          let s := (p^2)⁻¹ • double u v (marks z a)
          positiveLoss z (once u v z r) (twice u v z r s) ≤ e) :
    gap u v f ≤ (8 * recoverCost M + 2)*e := by
  let z := restrict R f
  let r := p⁻¹ • single u v (mark z c)
  let s := (p^2)⁻¹ • double u v (marks z a)
  have hg := gap_nn u v f
  have hbase := (kappa_nn ..).trans P.small
  have hm := P.clamp.positive
  have hbig : e ≤ 4*e + 16*ε*M*gap u v f := by
    linarith only [hbase,show 0 ≤ 16*ε*M*gap u v f by positivity]
  have hx : Input R u v M z r s (4*e + 16*ε*M*gap u v f) :=
    { clamp := P.clamp
      lives := B.supported
      first := lives_scale (B.supported.marked P.clamp.stable c) _
      symmetric := boson_restrict hf P.perm
      positive := fun Y ↦ mul_nonneg (flag_nn _) (hn Y)
      size := (square_upper ((rms_restrict R f).trans hs)).trans_eq (by norm_num)
      atom := P.small.trans hbig
      atomSq := (show kappa N u ^ 2 ≤ kappa N u by
        rw [sq]; exact mul_le_of_le_one_right (kappa_nn ..) P.atom).trans (P.small.trans hbig)
      left := P.localU.trans hbig
      right := P.localV.trans hbig
      single := (B.single_scaled hp he).trans (h.1.trans hbig)
      double := (B.double_scaled hp he).trans (h.2.1.trans hbig)
      pair := P.pair B hp he ha hd hD hε h
      compare := hc.trans hbig }
  exact absorbed h hg hx.recover ((P.clamp.gap_tail P.normU P.normV hn).trans
    (add_le_add le_rfl P.tail))

end Turn

end CoulombBEC
