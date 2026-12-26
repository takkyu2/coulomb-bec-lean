module

public import CoulombBEC.AreaSurvey
public import CoulombBEC.FixedRates
public import CoulombBEC.CensusBounds

/-!
# A count moment with exponent linear down to zero
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {L a : ℝ} {z : Q → Site}
    {f : Amp b.N} {F : FieldFn b.N}

def pilePrice (p : Pricing) (L : ℝ) :=
  1 + 2*|censusPrice p.s (areaConstant L) (areaConstant L) 1| * volumeHalf

theorem pilePrice_pos (p : Pricing) (L : ℝ) : 0 < pilePrice p L := by
  have := volumeHalf_pos
  unfold pilePrice
  positivity

theorem exp_small {x K M : ℝ} (ha : 0 ≤ a) (he : a ≤ 1) (hn : 0 ≤ M) (hk : 2*K ≤ M) :
    exp (a*x) ≤ exp (a*M) + exp (x-K)^2 := by
  rcases le_total x M with hl | hl
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl ha)) (sq_nonneg _)
  · refine le_add_of_nonneg_of_le (exp_pos _).le ?_
    rw [sq,← exp_add,exp_le_exp]
    linarith only [hk,hl,mul_le_of_le_one_left (hn.trans hl) he]

theorem Ground.pile_moment [Nonempty Q] (h : Ground b f) (hF : RealWave F f)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hz : AreaCount b.side L z) (ha : 0 ≤ a) (he : a ≤ 1) :
    expect F (fun X ↦ exp (a * siteTally (halfPile b.side 3 z) X)) ≤
      2 * exp (a * (pilePrice p L * b.density * Fintype.card Q)) := by
  let g := halfPile b.side 3 z
  let M := pilePrice p L * b.density * Fintype.card Q
  let C := censusPrice p.s (areaConstant L) (areaConstant L) 1
  let K := C * b.density * physicalMass b.side g
  have hm : 0 ≤ M := by
    have := pilePrice_pos p L
    have := b.density_pos
    unfold M
    positivity
  have hp : 0 ≤ physicalMass b.side g := mul_nonneg (pow_nonneg b.side_pos.le _)
    (MeasureTheory.integral_nonneg (halfPile_nn b.side_pos 3 z))
  have hk : 2*K ≤ M := by
    have hd' := b.density_pos
    calc
      _ ≤ 2*(|C| * b.density * (volumeHalf * Fintype.card Q)) := by
        unfold K
        gcongr
        · exact le_abs_self _
        · exact halfPile_volume b.side_pos z
      _ ≤ _ := by
        change _ ≤ (1+2*|C| * volumeHalf)*b.density*Fintype.card Q
        linarith only [show 0 ≤ b.density*(Fintype.card Q:ℝ) by positivity]
  have hh : expect F (fun X ↦ exp (siteTally g X-K)^2) ≤ 1 := by
    simpa only [one_mul] using h.census_moment hF p.short p.small p.gain hl hd
      (AreaCount.census (b:=b) hz) zero_le_one
  have hc : Continuous (siteTally (N:=b.N) g) := tally_cont (halfPile_cont b.side_pos _ _)
  have hu := (hc.sub (continuous_const (y:=K))).rexp.pow 2
  have hi := expect_mono hF.lp (((continuous_const (y:=a)).mul hc).rexp)
    ((continuous_const (y:=exp (a*M))).add hu) (fun _ ↦ exp_small ha he hm hk)
  change _ ≤ expect F (fun X ↦ exp (a*M) + exp (siteTally g X-K)^2) at hi
  rw [expect_add hF.lp continuous_const (show Continuous (fun X ↦ exp (siteTally g X-K)^2) from hu),
    expect_const,hF.mass_eq,h.2.2.1,mul_one] at hi
  refine hi.trans ((add_le_add le_rfl hh).trans ?_)
  change exp (a*M) + 1 ≤ 2 * exp (a*M)
  linarith only [one_le_exp (mul_nonneg ha hm)]

end CoulombBEC
