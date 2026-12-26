module

public import CoulombBEC.CloudDipoles

/-!
# Exact reallocation on a plateau of the reference orbitals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

namespace CloudDipoles
variable (h : CloudDipoles b z a μ e) (m : SpatialRule b s a μ)
include h m

omit [Fintype Q] in
theorem adjustment (u : Q → Torus b.N → ℝ) (i : Fin b.N) (X : Torus b.N)
    (q : Q) (y : J) :
    unitOrbit b a μ X i y^2 * (gateTilt b z u i q X * dipoleFrac μ e q y) =
      gateTilt b z u i q X / sampleMass b.side a μ 1 (site X i) * e q y := by
  by_cases he : e q y = 0
  · simp [dipoleFrac,he]
  by_cases hx : AtPocket b.side (site X i) (z q)
  · have ha := h.localize q y he
    have hy : siteRadius b.side (site X i-a y) ≤ 1/2 := by
      unfold AtPocket at hx ha
      linarith only [hx,ha,siteRadius_sub b.side_pos (site X i) (a y) (z q)]
    rw [m.orbit_sq,dipoleFrac,smearKernel,smearRad_near zero_lt_one (radius_nn b.side_pos _) hy]
    have hp := (m.pos y).ne'
    have hc := (cloudHeight_pos zero_lt_one).ne'
    have hs : 0 < sampleMass b.side a μ 1 (site X i) :=
      lt_of_lt_of_le (by norm_num) (m.norm1 _).1
    field_simp
  rw [gateTilt_off hx,zero_mul,mul_zero,zero_div,zero_mul]

theorem law_sq (hu : ProbeTilt b u) (i : Fin b.N) (X : Torus b.N) (y : J) :
    dipoleLaw b z a μ e u i X y ^ 2 - unitOrbit b a μ X i y^2 =
      -(∑ q, gateTilt b z u i q X / sampleMass b.side a μ 1 (site X i) * e q y) := by
  rw [dipoleLaw,mul_pow,Real.sq_sqrt (h.positive m hu i y X).le,mul_sub,mul_one,sub_right_comm,
    sub_self,zero_sub,signedShift,mul_sum]
  exact congrArg Neg.neg (sum_congr rfl fun q _ ↦ h.adjustment m u i X q y)

theorem law (hu : ProbeTilt b u) (i : Fin b.N) (X : Torus b.N) :
    ∑ y, dipoleLaw b z a μ e u i X y ^ 2 = 1 := by
  rw [← m.orbit_mass X i,← sub_eq_zero,← sum_sub_distrib]
  simp only [h.law_sq m hu,sum_neg_distrib]
  rw [sum_comm]
  simp only [← mul_sum,h.neutral,mul_zero,sum_const_zero,neg_zero]

theorem balance (hu : ProbeTilt b u) (i : Fin b.N) (X : Torus b.N) :
    Rebalance (markedPockets b z i X) (dipoleLaw b z a μ e u i X)
      (unitOrbit b a μ X i) (dipoleCoeff b z a μ u X i) e := by
  intro y
  rw [h.law_sq m hu,mul_neg,mul_sum]
  refine congrArg Neg.neg (sum_congr rfl fun q _ ↦ ?_)
  rw [gateTilt,dipoleCoeff,← h.apart.marks_gate q i X]
  ring

end CloudDipoles

theorem SpatialRule.mass_pos (m : SpatialRule b s a μ) (x : Site) :
    0 < sampleMass b.side a μ 1 x :=
  lt_of_lt_of_le (by norm_num) (m.norm1 x).1

omit [Fintype Q] in
theorem SpatialRule.dipole_size (m : SpatialRule b s a μ) (hu : ProbeTilt b u) (z : Q → Site)
    (X : Torus b.N) (q : Q) : ∑ i, |dipoleCoeff b z a μ u X i q| ≤ b.density := by
  have h₀ (i : Fin b.N) : |dipoleCoeff b z a μ u X i q| ≤ 2 * pocketMark b (z q) i X^2 := by
    rw [dipoleCoeff,abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (m.mass_pos _),
      div_le_iff₀ (m.mass_pos _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (hu.small q X)).trans (by
      linarith only [mul_le_mul_of_nonneg_left (m.norm1 (site X i)).1
        (sq_nonneg (pocketMark b (z q) i X))])
  refine (sum_le_sum fun i _ ↦ h₀ i).trans ?_
  rw [← mul_sum,pocketMark_sum]
  linarith only [pocketMass_le (z q) X,b.density_pos]

theorem CloudDipoles.perturb (h : CloudDipoles b z a μ e) (m : SpatialRule b s a μ)
    (hd : 1 ≤ b.density) (hu : ProbeTilt b u) :
    Perturb b a μ e (markedPockets b z) (dipoleLaw b z a μ e u) (dipoleCoeff b z a μ u) :=
  ⟨h.mass,markedPockets_smooth m.rad1 hd z,h.smooth m hu,h.apart.marks_half,
    h.law m hu,h.balance m hu,m.dipole_size hu z⟩

end CoulombBEC
