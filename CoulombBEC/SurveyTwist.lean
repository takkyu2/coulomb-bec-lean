module

public import CoulombBEC.InterpolatedFloor
public import CoulombBEC.ContinuousField
public import CoulombBEC.RegionalEstimate

/-!
# The quadratic form penalty for an arbitrary signed survey
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {g : Site → ℝ} {E K A : ℝ} {c : Q → ℝ}

def twistPrice (s K A : ℝ) := censusFee s K K (A^2*K) * K

theorem twistPrice_nn (p : Pricing) (hk : 1 ≤ K) (A : ℝ) : 0 ≤ twistPrice p.s K A :=
  mul_nonneg (censusFee_nn p.short hk hk (mul_nonneg (sq_nonneg _) (zero_le_one.trans hk)))
    (zero_le_one.trans hk)

theorem Survey.twist (w : Survey b z a μ e g K) (h : Bottom b E) (p : Pricing)
    (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hc : ∀ q, |c q| ≤ A) :
    TestFloor b.side (E - twistPrice p.s K A * Fintype.card Q / b.density)
      (pairPotential b (greenKernel b.side 1) -
        realDir b.side (linearProbe c (cloudMeter b a e))) := by
  have hp := b.density_pos
  have hn : 0 ≤ A^2*K := mul_nonneg (sq_nonneg _) (zero_le_one.trans w.census.k)
  have hu := green_kernel (b:=b) zero_lt_one (by linarith only [hl])
  have hv := linearProbe_smooth w.smooth c
  refine (h.test_floor hu).interpolate
    (h.census p.short p.small hl hd p.gain w.census hn) b.side_pos (one_le_pow₀ hd (n:=2))
    (hu.integrable.sub (cont_int (hv.real_cont b.side_pos))) ?_
  intro X
  have hm := mul_le_mul_of_nonneg_left (linearProbe_dir w.smooth b.side_pos hc X)
    (sq_nonneg b.density)
  have hg := mul_le_mul_of_nonneg_left (w.grad X) (sq_nonneg A)
  have hf := mul_le_mul_of_nonneg_left w.volume
    (mul_nonneg (censusFee_nn p.short w.census.k w.census.size hn) hp.le)
  simp only [Pi.sub_apply,twistPrice]
  rw [mul_add (b.density^2), show b.density^2 * (censusFee p.s K K (A^2*K)*K *
    Fintype.card Q / b.density) =
    censusFee p.s K K (A^2*K) * b.density * (K*Fintype.card Q) by field_simp]
  linarith only [hm,hg,hf]

end CoulombBEC
