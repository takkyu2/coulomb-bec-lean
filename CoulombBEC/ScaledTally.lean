module

public import CoulombBEC.TallySlope
public import CoulombBEC.RegularPaint
public import CoulombBEC.CountTilt

/-!
# All fixed exponential moments and arbitrary coupling to a bounded spatial weight
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {s K B c E : ℝ} {w g : Site → ℝ}
    {ψ : Amp b.N} {F : FieldFn b.N}

def tallyOrder (K c : ℝ) := c + 2*c^2*K

theorem tallyOrder_nn (hk : 0 ≤ K) (hc : 0 ≤ c) : 0 ≤ tallyOrder K c := by
  unfold tallyOrder
  positivity

theorem Ground.scaled_tally (h : Ground b ψ) (hF : RealWave F ψ) (hs : 0 < s)
    (ht : s < 1) (hg : innerGain s) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hw : RegularMask b K w) (hc : 0 ≤ c) :
    expect F (fun X ↦ Real.exp (c * siteTally w X -
      tallyFee s K (tallyOrder K c) * b.density * physicalMass b.side w)^2) ≤ 1 := by
  let L := tallyFee s K (tallyOrder K c) * b.density * physicalMass b.side w
  have hu := green_kernel (b:=b) zero_lt_one (by linarith only [hl])
  let V : Torus b.N → ℝ := c • siteTally w
  have hv : BoxSmooth b.side V := hw.tally_smooth.scale _
  have hy : Continuous (fun X : Torus b.N ↦ tallyOrder K c*siteTally w X-L) :=
    (continuous_const.mul (tally_cont hw.cont)).sub continuous_const
  refine h.exp_gain (V:=V - fun _ ↦ L) hF hu hy
    (h.bottom.tally_floor hs ht hl hd hg hw (tallyOrder_nn hw.valid hc))
      (hv.sub (BoxSmooth.const b.side L)) zero_lt_one (fun X ↦ ?_)
  have he : realDir b.side (V - fun _ ↦ L) X = c^2 * realDir b.side (siteTally w) X := by
    simp only [realDir,hv.d_sub (BoxSmooth.const b.side L) b.side_pos,axisD_const,Pi.sub_apply,
      Pi.zero_apply,sub_zero,V,hw.tally_smooth.d_scale b.side_pos,Pi.smul_apply,
      smul_eq_mul,mul_pow,mul_sum]
  rw [he,Pi.sub_apply]
  change _ + 1 * (c * siteTally w X-L) ≤ _
  unfold tallyOrder
  linarith only [mul_le_mul_of_nonneg_left (hw.tally_bound X) (sq_nonneg c)]

structure Census (ℓ K B : ℝ) (g : Site → ℝ) : Prop where
  k : 1 ≤ K
  size : 1 ≤ B
  pos : ∀ z, 0 < g z
  bound : ∀ z, g z ≤ B
  local_le : ComparableWeight ℓ K g
  cont : Continuous g

theorem physical_mass_le {ℓ : ℝ} (hl : 0 < ℓ) (hg : Continuous g)
    (hw : Continuous w) (he : ∀ z, w z ≤ K*g z) :
    physicalMass ℓ w ≤ K * physicalMass ℓ g := by
  rw [physicalMass,physicalMass,mul_left_comm K,← integral_const_mul (μ:=volume) K g]
  exact mul_le_mul_of_nonneg_left (integral_mono (cont_int (μ:=volume) hw)
    ((cont_int hg).const_mul K) he) (pow_pos hl _).le

theorem tally_le {N : ℕ} (he : ∀ z, g z ≤ K*w z) (X : Torus N) :
    siteTally g X ≤ K*siteTally w X := by
  rw [siteTally,siteTally,mul_sum]
  exact sum_le_sum fun i _ ↦ he _

end CoulombBEC
