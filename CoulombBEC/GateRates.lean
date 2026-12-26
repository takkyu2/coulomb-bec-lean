module

public import CoulombBEC.RoundedSite
public import CoulombBEC.CombinedFailures
public import CoulombBEC.LongRate

/-!
# Simultaneous endpoint and long-excursion failure bounds
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {τ E L R a B : ℝ} {z : Q → Site}
    {f : Amp b.N} {F : FieldFn b.N} {p : Pricing} {t w : Finset Space}

def PathGrid.unready (j : PathGrid b τ) (R c M : ℝ) (t : Finset Space) (x : Site)
    (y : j.Path) :=
  ¬ReadySite b R c M t x (meshConfig (j.finish y))

def PathGrid.excess (j : PathGrid b τ) (R a : ℝ) (x : Site) (y : j.Path) :=
  a * b.density ≤ j.longHits R x y

theorem Ground.joint_unready (h : Ground b f) (hF : RealWave F f)
    (hp : OuterScale p R) (hl : 3*(R+1) < b.side/2) (hd : 1 ≤ b.density)
    (hz : WideSites b.side R z) (hw : ProbeCover R w) (hn : ProbeNet t)
    (ha : AreaCount b.side L z)
    (hd' : witnessScale (Fintype.card (Alert w t)) (fixedRate p R w) ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ E F, JointFailure b E (siteRate p R w t/2) b.density j
      (fun q ↦ j.unready (R+1) (deficitRate p R) (readyLevel p R L w+1) t (z q)) := by
  apply joint_failure (U:=fun j q ↦ j.unready (R+1) (deficitRate p R)
    (readyLevel p R L w+1) t (z q))
  intro s hs
  let := hs.to_subtype
  have ha' : AreaCount b.side L (fun q : s ↦ z q) := by simpa using ha.sub s 0
  have hz' : WideSites b.side R (fun q : s ↦ z q) :=
    fun i j hij ↦ hz i j (fun h ↦ hij (Subtype.ext h))
  exact h.grid_unready hF hp hl hd hz' hw hn ha' hd' hτ ht

theorem Ground.joint_excess (h : Ground b f) (hF : RealWave F f)
    (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hz : AreaCount b.side L z)
    (hR : 0 ≤ R) (ha : 0 < a) (hb : TripRule p L R a B)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hp : τ*tripCost B ≤ 1)
    (hd' : 2 ≤ tripRate R a * b.density) :
    ∀ᶠ j in refinements b τ (form b.side f) F, JointFailure b (form b.side f)
      (tripRate R a) b.density j (fun q ↦ j.excess R a (z q)) := by
  apply joint_failure (U:=fun j q ↦ j.excess R a (z q))
  intro s hs
  let := hs.to_subtype
  have ha' : AreaCount b.side L (fun q : s ↦ z q) := by simpa using hz.sub s 0
  filter_upwards [h.long_arrivals hF hl hd ha' hR ha hb hτ ht hp hd',
    grid_ready b τ (form b.side f) F] with j he hj
  refine le_trans (hj.1.1.subset hτ ?_) he
  intro y hy
  rw [mul_comm _ (Fintype.card s:ℝ),← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun q _ ↦ hy q

end CoulombBEC
