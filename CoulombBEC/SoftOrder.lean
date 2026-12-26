module

public import CoulombBEC.CloudApproximation

/-!
# Smooth lower comparison with the exact neutral background correction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped ContDiff
variable {N : ℕ} {b : Box} {R : ℝ} {U H : Site → ℝ} {c : ℝ}

theorem cloud_relative_smooth (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2)
    (i j : Fin N) : BoxSmooth b.side (fun X ↦ cloudAt b.side R (relativeSite i j X)) := by
  let L := fun x : Positions N ↦ fun a : Axis N ↦ x (i,a.2) - x (j,a.2)
  have hc : ContDiff ℝ ∞ L := by unfold L; fun_prop
  have he (x : Positions N) :
      site (wrap b.side (L x)) i - 0 = relativeSite i j (wrap b.side x) := by
    ext
    simp [L,relativeSite,site,wrap,sub_div]
  have hf := cloudAt_smooth hl hr hs i 0
  unfold BoxSmooth at *
  simpa only [Function.comp_def,he] using (hf.comp hc)

theorem soft_smooth (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2) :
    BoxSmooth b.side (pairPotential b (cloudAt b.side R)) :=
  (BoxSmooth.finSum (s:=univ) (fun i _ ↦ BoxSmooth.finSum (s:=univ.erase i)
    (fun j _ ↦ cloud_relative_smooth hl hr hs i j))).scale _

def neutralFactor (b : Box) :=
  (4*b.density)⁻¹ * ∑ i : Fin b.N, ∑ _j ∈ univ.erase i, (1:ℝ)

theorem neutralFactor_nn (b : Box) : 0 ≤ neutralFactor b :=
  mul_nonneg (by have := b.density_pos; positivity)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ zero_le_one)

theorem pair_constant (b : Box) (c : ℝ) (X : Torus b.N) :
    pairPotential b (fun _ ↦ c) X = neutralFactor b * c := by
  simp only [pairPotential,neutralFactor,mul_assoc,sum_mul,one_mul]

theorem pair_le (b : Box) (h : ∀ x, U x ≤ H x) (X : Torus b.N) :
    pairPotential b U X ≤ pairPotential b H X :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ h _)
    (by have := b.density_pos; positivity)

theorem pair_le_ae (b : Box) (h : ∀ᵐ x, U x ≤ H x + c) :
    ∀ᵐ X, pairPotential b U X ≤ pairPotential b H X + neutralFactor b * c := by
  have hi (i j : Fin b.N) : ∀ᵐ X, j ∈ univ.erase i →
      U (relativeSite i j X) ≤ H (relativeSite i j X) + c := by
    by_cases hj : j ∈ univ.erase i
    · exact ((relativeSite_preserving (ne_of_mem_erase hj).symm).quasiMeasurePreserving.ae h).mono
        (fun _ he _ ↦ he)
    exact ae_of_all _ fun _ he ↦ (hj he).elim
  filter_upwards [ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hi i))] with X hX
  rw [← pair_constant b c X]
  simp only [pairPotential,← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ hX i j hj)
    (by have := b.density_pos; positivity)

theorem green_floor (b : Box) : ∃ C : ℝ, ∀ X, C ≤ pairPotential b (greenKernel b.side 1) X := by
  have hc := siteSeries_cont ((longSymbol_sum b.side_pos zero_lt_one).div_const (b.side^3))
  obtain ⟨A,hA⟩ := isCompact_univ.bddBelow_image (Complex.continuous_re.comp hc).continuousOn
  let c := A - ∫ z, siteCore b.side 1 z
  refine ⟨neutralFactor b*c,fun X ↦ ?_⟩
  rw [← pair_constant b c X]
  refine pair_le b (fun z ↦ ?_) X
  have hm : A ≤ longKernel b.side 1 z := hA (Set.mem_image_of_mem _ (Set.mem_univ z))
  unfold greenKernel centeredCore c
  linarith only [hm,siteCore_nn b.side_pos 1 z]

theorem soft_le (hl : 1 < b.side/2) (hr : 0 < R) (hs : R < b.side/2) :
    ∀ᵐ X, pairPotential b (cloudAt b.side R) X ≤
      pairPotential b (greenKernel b.side 1) X + neutralFactor b * (neutralMass R / b.volume) := by
  apply pair_le_ae
  filter_upwards [(green_kernel (b:=b) zero_lt_one hl).point_gain hr hs] with z hz
  unfold cloudAt
  rw [hz]
  exact add_le_add (sub_le_self _ (loss_nn hr (radius_nn b.side_pos z))) le_rfl

end CoulombBEC
