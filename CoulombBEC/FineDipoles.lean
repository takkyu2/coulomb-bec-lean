module

public import CoulombBEC.FineRule

/-!
# Two small clouds at nearby sites give an admissible dipole
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}
    {x₀ x₁ : Q → Site}

def dipoleUnit : ℝ := (1/16)^3 / 8

theorem dipoleUnit_pos : 0 < dipoleUnit := by norm_num [dipoleUnit]
theorem dipoleUnit_small : dipoleUnit ≤ 1 := by norm_num [dipoleUnit]

theorem dipoleUnit_height : 4*dipoleUnit*cloudHeight probeRadius = cloudHeight 1 / 2 := by
  unfold cloudHeight probeRadius dipoleUnit
  have := smearMass_pos
  field_simp
  ring

def fineDiff (b : Box) (a : J → Site) (μ : J → ℝ) (x₀ x₁ : Q → Site) (q : Q) (y : J) :=
  dipoleUnit * (fineMass b a μ (x₁ q) y - fineMass b a μ (x₀ q) y)

theorem fineMass_outside {x z : Site} {y : J} (hx : siteRadius b.side (x-z) ≤ 1/8)
    (hy : ¬ AtPocket b.side (a y) z) : fineMass b a μ x y = 0 := by
  have he : probeRadius ≤ siteRadius b.side (x-a y) := by
    have ht := siteRadius_sub b.side_pos (a y) z x
    rw [radius_flip _ (a y) x,radius_flip _ z x] at ht
    unfold AtPocket at hy
    unfold probeRadius
    linarith only [ht,hx,hy]
  rw [fineMass,smearKernel,smearRad_far probeRadius_pos he,mul_zero,zero_div]

omit [Fintype Q] in
theorem FineRule.dipoles (m : FineRule b s a μ) (hz : ApartSites b.side z)
    (h₀ : ∀ q, siteRadius b.side (x₀ q-z q) ≤ 1/8)
    (h₁ : ∀ q, siteRadius b.side (x₁ q-z q) ≤ 1/8) :
    CloudDipoles b z a μ (fineDiff b a μ x₀ x₁) := by
  have ht (q : Q) (y : J) : |fineDiff b a μ x₀ x₁ q y| ≤
      dipoleUnit * (fineMass b a μ (x₁ q) y + fineMass b a μ (x₀ q) y) := by
    rw [fineDiff,abs_mul,abs_of_pos dipoleUnit_pos]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) dipoleUnit_pos.le
    rw [abs_of_nonneg (m.positive _ _),abs_of_nonneg (m.positive _ _)]
  refine ⟨hz,fun q ↦ ?_,fun q y he ↦ ?_,fun q ↦ ?_,fun q y ↦ ?_⟩
  · simp only [fineDiff,← mul_sum,sum_sub_distrib,m.total_fine,sub_self,mul_zero]
  · by_contra hy
    exact he (by rw [fineDiff,fineMass_outside (h₁ q) hy,
      fineMass_outside (h₀ q) hy,sub_self,mul_zero])
  · refine (sum_le_sum fun y _ ↦ ht q y).trans ?_
    rw [← mul_sum,sum_add_distrib,m.total_fine,m.total_fine]
    linarith only [dipoleUnit_small]
  refine (ht q y).trans ((mul_le_mul_of_nonneg_left (add_le_add (m.upper_fine _ _)
    (m.upper_fine _ _)) dipoleUnit_pos.le).trans_eq ?_)
  linarith only [congrArg (fun t ↦ μ y*t) dipoleUnit_height]

end CoulombBEC
