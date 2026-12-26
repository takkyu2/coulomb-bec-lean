module

public import CoulombBEC.InfiniteSample
public import CoulombBEC.PeriodicDecay
public import CoulombBEC.PeriodicForce

/-!
# Sampling the smooth force and including the self term in the Hessian
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {F : FieldFn b.N} {u : Wave → ℝ}

def samplePrice (d R : ℝ) := 4 * smoothSize R * electricCost 2 / d

def siteField (b : Box) (u : Wave → ℝ) (i : Fin b.N) (X : Torus b.N) :=
  (↑(1 / (2*b.density)):ℂ) * sampleSeries u i X

theorem factor_norm (b : Box) : ‖(↑(1 / (2*b.density)):ℂ)‖ = 1 / (2*b.density) := by
  have := b.density_pos
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem Ground.site_sample (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hu : Summable u) (he : ∀ t, FieldDecay b.side (sampleSize b.side R) u t) :
    IntBudget (positionLaw F) (fun X ↦ ∑ i, ‖siteField b u i X‖^2) (b.N * samplePrice b.density R) := by
  have hg := (h.sample_power hl hd hF hu (sampleSize_pos b.side_pos R) he).scale
    (sq_nonneg (1 / (2*b.density)))
  simp only [siteField,norm_mul,factor_norm,mul_pow,← mul_sum]
  apply hg.weaken
  have hn := b.num_pos
  have hp := b.side_pos
  unfold electricScale sampleSize samplePrice Box.density Box.volume
  exact le_of_eq (by field_simp; ring)

theorem far_sample (b : Box) (R : ℝ) (i : Fin b.N) (a : Three) (X : Torus b.N) :
    farForce b R (i,a) X = siteField b (diffSymbol b.side a (farSymbol b.side R)) i X := by
  rw [farForce,bondForce,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,siteField,sampleSeries]
  change _ * (∑ j ∈ univ.erase i, smoothBond b.side R i j a X) =
    _ * (∑ j, smoothBond b.side R i j a X)
  rw [← sum_erase_add _ (fun j ↦ smoothBond b.side R i j a X) (mem_univ i),
    smoothBond_zero,Pi.zero_apply,add_zero]

def farDiagonal (b : Box) (R : ℝ) (a : Axis b.N) (c : Three) :=
  siteField b (diffSymbol b.side a.2 (diffSymbol b.side c (farSymbol b.side R))) a.1

def diagonalPower (b : Box) (R : ℝ) (X : Torus b.N) :=
  ∑ a, ∑ c, ‖farDiagonal b R a c X‖^2

theorem Ground.far_force (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hr : 0 < R) :
    IntBudget (positionLaw F) (vectorPower (farForce b R)) (b.N * (3 * samplePrice b.density R)) := by
  have hh := IntBudget.repeated (s:=univ) fun a _ ↦ h.site_sample hl hd hF
    ((far_rapid b.side_pos hr).diff a).sum (far_grad_decay b.side_pos hr a)
  have he : vectorPower (farForce b R) = fun X ↦ ∑ a, ∑ i,
      ‖siteField b (diffSymbol b.side a (farSymbol b.side R)) i X‖^2 := by
    funext X
    rw [vectorPower,Fintype.sum_prod_type,sum_comm]
    simp only [far_sample]
  rw [he]
  exact hh.weaken (le_of_eq (by simp; ring))

theorem Ground.far_diagonal (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hr : 0 < R) :
    IntBudget (positionLaw F) (diagonalPower b R) (b.N * (9 * samplePrice b.density R)) := by
  have hh := IntBudget.repeated (s:=univ) fun a _ ↦ IntBudget.repeated (s:=univ) fun c _ ↦
    h.site_sample hl hd hF (((far_rapid b.side_pos hr).diff c).diff a).sum
      (far_second_decay b.side_pos hr a c)
  have he : diagonalPower b R = fun X ↦ ∑ a : Three, ∑ c : Three, ∑ i,
      ‖farDiagonal b R (i,a) c X‖^2 := by
    funext X
    rw [diagonalPower,Fintype.sum_prod_type,sum_comm]
    exact sum_congr rfl fun _ _ ↦ sum_comm
  rw [he]
  exact hh.weaken (le_of_eq (by simp; ring))

end CoulombBEC
