module

public import CoulombBEC.WeightedRatio
public import CoulombBEC.SecondTrace

/-!
# Exact stress identity in relative gradients for a symmetric strain
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F G H Z U V : FieldFn N}

theorem Transverse.ratio_move (hg : Transverse F G) (H Z U : FieldFn N) :
    testPair U (ratioProd F G Z) H = -testPair U Z (ratioProd F G H) := by
  rw [testPair_apply,testPair_apply,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hg.re,hg.im] with x hx hy
  simp only [ratioProd,map_mul,map_div₀,hx,hy]
  ring

namespace WaveFrame

variable {b : Box} {f g : Amp b.N}
  (A : WaveFrame b.side f) (B : WaveFrame b.side g)

theorem score_lp (h : Ground b f) (hz : Domain b.side g) (a : Axis b.N) :
    MemLp (ratioProd A.val (A.D a) B.val) 2 volume := by
  have hr := (A.rel_form B h hz).1 a
  have he : ratioProd A.val (A.D a) B.val = B.D a - A.rel B a := by
    funext x
    simp only [Pi.sub_apply,rel,relativeGrad,ratioProd,sub_sub_cancel]
  rw [he]
  exact (B.first a).lp.sub hr

theorem normal (h : Ground b f) (a : Axis b.N) : Transverse A.val (A.D a) :=
  ⟨A.base.lp,(A.first a).lp,h.nonvanishing A.base,h.real_position A.base,h.imag_momentum (A.first a)⟩

theorem score_pair (h : Ground b f) (hz : Domain b.side g) (a : Axis b.N)
    {U G : FieldFn b.N} (hu : BoundedWave U) (hg : MemLp G 2 volume) :
    testPair U (B.D a) G = testPair U (A.rel B a) G +
      testPair U (ratioProd A.val (A.D a) B.val) G := by
  have he := wavePair_left_sub (B.first a).lp (A.score_lp B h hz a) (hu.lp hg)
  exact (sub_eq_iff_eq_add.mp he.symm)

def adjustedTerm (a c k : Axis b.N) (Z T : FieldFn b.N) :=
  2*testPair Z (A.rel B a) (A.H c k) + testPair T (A.rel B a) (A.D c) -
    testPair Z (A.rel B k) (ratioProd A.val (A.D a) (A.D c))

theorem relative_tensor (h : Ground b f) (hz : Domain b.side g) (a c k : Axis b.N)
    {Z T : FieldFn b.N} (hu : AxisJet b.side k Z T) :
    A.tensorTerm B a c k Z T + A.tensorTerm B c a k Z T =
      A.adjustedTerm B a c k Z T + A.adjustedTerm B c a k Z T := by
  have hp := (h.log_fourth A.base A.first).1
  have he := (A.normal h a).weighted_pair (A.normal h c) (A.diff k)
    (A.diff2 a k) (A.diff2 c k) (B.diff k) hu (A.normal h k).im
    (hp a a) (hp c c) (hp c a) (hp k a) (hp k c)
    (A.score_lp B h hz a) (A.score_lp B h hz c) (A.score_lp B h hz k)
  rw [tensorTerm,tensorTerm,adjustedTerm,adjustedTerm,
    A.score_pair B h hz a hu.val (A.second c k).lp,
    A.score_pair B h hz c hu.val (A.second a k).lp,
    A.score_pair B h hz a hu.coeff (A.first c).lp,
    A.score_pair B h hz c hu.coeff (A.first a).lp,
    (A.normal h a).ratio_move (A.D c) B.val T,(A.normal h c).ratio_move (A.D a) B.val T,
    ratioProd_swap A.val (A.D c) (A.D a)]
  unfold rel
  linear_combination 2 * he

end WaveFrame

end CoulombBEC
