module

public import CoulombBEC.NormalizedDirection

/-!
# A smooth, exactly normalized distribution of local centres for each particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant
variable {i j : Fin b.N} {X : Torus b.N}

def unitEntry (b : Box) (a : J → Site) (μ : J → ℝ) (i : Fin b.N) (y : J) : Torus b.N → ℝ :=
  Real.sqrt (μ y * cloudHeight 1) • sampleBump b.side 1 i (a y)

def unitOrbit (b : Box) (a : J → Site) (μ : J → ℝ) (X : Torus b.N)
    (i : Fin b.N) (y : J) := rayCoord (unitEntry b a μ i) y X

namespace SpatialRule
variable (m : SpatialRule b s a μ)
include m

theorem entry_sq (i : Fin b.N) (y : J) (X : Torus b.N) :
    unitEntry b a μ i y X ^ 2 = μ y * smearKernel b.side 1 (site X i-a y) := by
  rw [unitEntry,Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt
    (mul_nonneg (m.pos y).le (cloudHeight_pos zero_lt_one).le),mul_assoc]
  rfl

theorem entry_mass (i : Fin b.N) (X : Torus b.N) :
    ∑ y, unitEntry b a μ i y X ^ 2 = sampleMass b.side a μ 1 (site X i) := by
  simp only [m.entry_sq,sampleMass]

theorem entry_low (i : Fin b.N) (X : Torus b.N) :
    1/2 ≤ ∑ y, unitEntry b a μ i y X ^ 2 := by rw [m.entry_mass]; exact (m.norm1 _).1

theorem entry_smooth (i : Fin b.N) (y : J) : BoxSmooth b.side (unitEntry b a μ i y) :=
  (sampleBump_smooth b.side_pos zero_lt_one m.rad1 i (a y)).scale _

theorem orbit_smooth (i : Fin b.N) (y : J) :
    BoxSmooth b.side (fun X ↦ unitOrbit b a μ X i y) :=
  rayCoord_smooth (m.entry_smooth i) (m.entry_low i) y

theorem orbit_sq (X : Torus b.N) (i : Fin b.N) (y : J) :
    unitOrbit b a μ X i y ^2 = μ y * smearKernel b.side 1 (site X i-a y) /
      sampleMass b.side a μ 1 (site X i) := by
  rw [unitOrbit,rayCoord_sq,m.entry_mass,m.entry_sq]

theorem orbit_mass (X : Torus b.N) (i : Fin b.N) :
    ∑ y, unitOrbit b a μ X i y ^2 = 1 := by
  simp only [m.orbit_sq,← sum_div]
  exact div_self (lt_of_lt_of_le (by norm_num) (m.norm1 (site X i)).1).ne'

theorem orbit_bound (X : Torus b.N) (i : Fin b.N) (y : J) :
    unitOrbit b a μ X i y ^2 ≤
      2*cloudHeight 1 * (μ y * reached b.side 1 (site X i-a y)) := by
  rw [m.orbit_sq]
  have hc := cloudHeight_pos zero_lt_one
  have h := (m.norm1 (site X i)).1
  rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h)]
  have hn := mul_nonneg (m.pos y).le (reached_nn b.side 1 (site X i-a y))
  linarith only [mul_le_mul_of_nonneg_left (smear_support zero_lt_one b.side
    (site X i-a y)) (m.pos y).le,mul_le_mul_of_nonneg_left h (mul_nonneg hc.le hn)]

theorem orbit_near {y : J} (hy : unitOrbit b a μ X i y ≠ 0) :
    siteRadius b.side (site X i-a y) ≤ 1 := by
  by_contra he
  have hh := m.orbit_bound X i y
  rw [reached,ite_eq_right he,mul_zero,mul_zero] at hh
  exact (sq_pos_of_ne_zero hy).not_ge hh

end SpatialRule

end CoulombBEC
