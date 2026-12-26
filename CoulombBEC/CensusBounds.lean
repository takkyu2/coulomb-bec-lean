module

public import CoulombBEC.ScaledTally

/-!
# Counting penalties and exponential moments for continuous weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {s K B c E : ℝ} {w g : Site → ℝ}
    {ψ : Amp b.N} {F : FieldFn b.N}

def censusFee (s K B c : ℝ) := tallyFee s (paintTax K) (c*(8*B*K)) * K

def censusPrice (s K B c : ℝ) :=
  tallyFee s (paintTax K) (tallyOrder (paintTax K) (c*(8*B*K))) * K

theorem Bottom.census (h : Bottom b E) (hs : 0 < s) (ht : s < 1)
    (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hg : innerGain s)
    (hw : Census b.side K B g) (hp : 0 ≤ c) :
    TestFloor b.side E (pairPotential b (greenKernel b.side 1) -
      fun X ↦ c * siteTally g X - censusFee s K B c * b.density * physicalMass b.side g) := by
  obtain ⟨w,hw',ha,hb⟩ := regular_cover hl hw.k hw.size hw.local_le hw.pos hw.bound
  have hk := zero_lt_one.trans_le hw.k
  have hB := zero_lt_one.trans_le hw.size
  have hc : 0 ≤ c * (8*B*K) := by positivity
  have hu := green_kernel (b:=b) zero_lt_one (by linarith only [hl])
  refine (h.tally_floor hs ht hl hd hg hw' hc).mono_ae b.side_pos (hu.integrable.sub
    (cont_int ((continuous_const.mul (tally_cont hw.cont)).sub continuous_const)))
    (ae_of_all _ fun X ↦ ?_)
  simp only [Pi.sub_apply]
  refine sub_le_sub le_rfl (sub_le_sub ?_ ?_)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tally_le ha X) hp
  unfold censusFee
  exact (mul_le_mul_of_nonneg_left (physical_mass_le b.side_pos hw.cont hw'.cont hb)
    (mul_nonneg (tallyFee_nn hs (paintTax_nn hw.k) hc) b.density_pos.le)).trans_eq (by ring)

theorem Ground.census_moment (h : Ground b ψ) (hF : RealWave F ψ) (hs : 0 < s)
    (ht : s < 1) (hg : innerGain s) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hw : Census b.side K B g) (hp : 0 ≤ c) :
    expect F (fun X ↦ Real.exp (c * siteTally g X -
      censusPrice s K B c * b.density * physicalMass b.side g)^2) ≤ 1 := by
  obtain ⟨w,hw',ha,hb⟩ := regular_cover hl hw.k hw.size hw.local_le hw.pos hw.bound
  have hk := zero_lt_one.trans_le hw.k
  have hB := zero_lt_one.trans_le hw.size
  have hc : 0 ≤ c * (8*B*K) := by positivity
  have ht' := paintTax_nn hw.k
  have hy := mul_le_mul_of_nonneg_left (physical_mass_le b.side_pos hw.cont hw'.cont hb)
    (mul_nonneg (tallyFee_nn hs ht' (tallyOrder_nn ht' hc)) b.density_pos.le)
  refine le_trans (expect_mono hF.lp ?_ ?_ ?_) (h.scaled_tally hF hs ht hg hl hd hw' hc)
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul (tally_cont hw.cont)).sub continuous_const)).pow 2
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul (tally_cont hw'.cont)).sub continuous_const)).pow 2
  intro X
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_le_exp]
  refine sub_le_sub ?_ (hy.trans_eq (by unfold censusPrice; ring))
  rw [mul_assoc c]
  exact mul_le_mul_of_nonneg_left (tally_le ha X) hp

end CoulombBEC
