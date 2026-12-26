module

public import CoulombBEC.CenterSteps
public import CoulombBEC.PhysicalField
public import CoulombBEC.FieldAmplitude

/-!
# Changing a sparse family of sources while retaining the neutral reference
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {T : ℝ} {x z : Site} {I : Finset (Fin b.N)} {i : Fin b.N}

def rayWeight (ℓ : ℝ) (x : Site) := 1 / (1 + siteRadius ℓ x)^2

theorem rayWeight_nn (ℓ : ℝ) (x : Site) : 0 ≤ rayWeight ℓ x := by
  unfold rayWeight
  positivity

def rayCount (b : Box) (I : Finset (Fin b.N)) (X : Torus b.N) (z : Site) :=
  ∑ k ∈ I, rayWeight b.side (site X k-z)

theorem rayCount_nn (b : Box) (I : Finset (Fin b.N)) (X : Torus b.N) (z : Site) :
    0 ≤ rayCount b I X z := sum_nonneg fun _ _ ↦ rayWeight_nn _ _

def sourceLayer (b : Box) (I : Finset (Fin b.N)) (X : Torus b.N) (z : Site) :=
  ∑ k ∈ I, centerKernel b (site X k-z)

def sparseBase (b : Box) (I : Finset (Fin b.N)) (i : Fin b.N)
    (X Y : Torus b.N) (z : Site) :=
  (sourceLayer b Iᶜ X z + sourceLayer b (I.erase i) Y z) / b.density

theorem center_total (b : Box) (X : Torus b.N) (z : Site) :
    sourceLayer b univ X z / b.density = zeroReference b z X := by
  rw [sourceLayer,zeroReference,smoothPotential,← sub_div]
  simp only [centerKernel,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem layer_step (hl : 1 < b.side/2) (ht : 1 ≤ T) (X : Torus b.N)
    (hx : siteRadius b.side (x-z) ≤ T) (I : Finset (Fin b.N)) :
    |sourceLayer b I X x - sourceLayer b I X z| ≤ diffPrice T * rayCount b I X z := by
  rw [sourceLayer,sourceLayer,← sum_sub_distrib,rayCount,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ ↦ ?_)
  have hh := Reference.step hl ht (site X k-z) (y:=z-x)
    (by rw [radius_flip]; exact hx)
  rw [show site X k-z+(z-x)=site X k-x by abel] at hh
  rw [rayWeight,← mul_div_assoc,mul_one]
  exact hh

theorem sparseBase_change (b : Box) (I : Finset (Fin b.N)) (i : Fin b.N)
    (X Y : Torus b.N) (z : Site) :
    sparseBase b I i X Y z = zeroReference b z X +
      (sourceLayer b (I.erase i) Y z - sourceLayer b I X z) / b.density := by
  rw [sparseBase,← center_total,← add_div]
  have he : sourceLayer b I X z + sourceLayer b Iᶜ X z = sourceLayer b univ X z :=
    sum_add_sum_compl I _
  rw [← he]
  ring

def smoothPrice (T : ℝ) := netFactor T * (1+signalCost T) + 2*diffPrice T

theorem smoothPrice_pos (ht : 1 ≤ T) : 0 < smoothPrice T := by
  have := netFactor_pos T
  have := signalCost_nn ht
  have := diffPrice_pos (zero_lt_one.trans_le ht)
  unfold smoothPrice
  positivity

structure SourceControl (b : Box) (t : Finset Space) (I : Finset (Fin b.N))
    (X Y : Torus b.N) (z : Site) (A : ℝ) : Prop where
  probes : ∀ v ∈ t, |fieldIncrement b z v X| ≤ A
  density : localDensity b z X ≤ A
  initial : rayCount b I X z ≤ A * b.density
  final : rayCount b I Y z ≤ A * b.density

variable {X Y : Torus b.N} {t : Finset Space} {A : ℝ}

theorem SourceControl.nn (h : SourceControl b t I X Y z A) : 0 ≤ A :=
  (localDensity_nn ..).trans h.density

theorem SourceControl.change (h : SourceControl b t I X Y z A) (ht : 1 ≤ T)
    (hl : 3*T < b.side/2) (hn : ProbeNet t) (i : Fin b.N)
    (hx : siteRadius b.side (x-z) ≤ T) :
    |sparseBase b I i X Y x - sparseBase b I i X Y z| ≤ smoothPrice T * A := by
  have hb : 1 < b.side/2 := by linarith
  have hp := (diffPrice_pos (zero_lt_one.trans_le ht)).le
  have hs := (localOffset_bound ht hl hn z X h.nn h.probes x hx).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      h.density (signalCost_nn ht))) (netFactor_pos _).le)
  have he : rayCount b (I.erase i) Y z ≤ rayCount b I Y z :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun k _ _ ↦ rayWeight_nn _ _)
  have hg := (abs_sub _ _).trans (add_le_add
    ((layer_step hb ht Y hx (I.erase i)).trans (mul_le_mul_of_nonneg_left
      (he.trans h.final) hp)) ((layer_step hb ht X hx I).trans
        (mul_le_mul_of_nonneg_left h.initial hp)))
  have hv := div_le_div_of_nonneg_right hg b.density_pos.le
  rw [← show ∀ a : ℝ, |a/b.density| = |a|/b.density from
    fun a ↦ by rw [abs_div,abs_of_pos b.density_pos]] at hv
  rw [sparseBase_change,sparseBase_change,zeroReference,zeroReference]
  convert (abs_add_le _ _).trans (add_le_add hs hv) using 1
  · congr 1
    ring
  · unfold smoothPrice
    have := b.density_pos
    field_simp
    ring

end CoulombBEC
