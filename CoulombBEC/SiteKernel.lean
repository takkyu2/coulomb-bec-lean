module

public import CoulombBEC.PairMultiplier
public import CoulombBEC.LabelledEquation

/-!
# A periodic potential given by its real multiplier and its physical pair kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {U : Site → ℝ} {a : Wave → ℝ}
    {F G : FieldFn b.N} {f g : Amp b.N}

structure SiteKernel (b : Box) (U : Site → ℝ) (a : Wave → ℝ) : Prop where
  lp : MemLp (fun z ↦ (U z:ℂ)) 2 volume
  symbol : ∀ q, siteCoeff (fun z ↦ (U z:ℂ)) q = ((a q / b.volume:ℝ) : ℂ)
  bound : ∃ C : ℝ, ∀ q, |a q| ≤ C * green b.side q

def pairPotential (b : Box) (U : Site → ℝ) (X : Torus b.N) : ℝ :=
  (4*b.density)⁻¹ * ∑ i, ∑ j ∈ univ.erase i, U (relativeSite i j X)

def potentialAct (b : Box) (U : Site → ℝ) (F : FieldFn b.N) : FieldFn b.N :=
  fun X ↦ (pairPotential b U X:ℂ)*F X

theorem potentialAct_eq (b : Box) (U : Site → ℝ) (F : FieldFn b.N) (X : Torus b.N) :
    potentialAct b U F X =
      (((4*b.density)⁻¹:ℝ) : ℂ) * ∑ i, ∑ j ∈ univ.erase i,
        pairAct i j (fun z ↦ U z) F X := by
  simp only [potentialAct,pairPotential,Complex.ofReal_mul,Complex.ofReal_sum,mul_assoc,
    sum_mul,pairAct]

theorem pairs_erase (f g : Amp N) (q : Wave) :
    pairs f g q = ∑ i, ∑ j ∈ univ.erase i, corr f g (transfer i j q) := by
  unfold pairs
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_erase_add _ _ (mem_univ i),ite_eq_left rfl,add_zero]
  exact sum_congr rfl fun j hj ↦ ite_eq_right (ne_of_mem_erase hj).symm

theorem SiteKernel.act (hu : SiteKernel b U a) (hf : Regular b.side f) (ha : RealWave F f) :
    MemLp (potentialAct b U F) 2 volume := by
  rw [show potentialAct b U F = _ from funext (potentialAct_eq b U F)]
  exact (memLp_finsetSum _ (fun i _ ↦ memLp_finsetSum _ (fun j hj ↦
    hf.pair_lp b.side_pos (ne_of_mem_erase hj).symm ha hu.lp))).const_mul _

theorem SiteKernel.absolute (hu : SiteKernel b U a) (hf : Regular b.side f) (hg : Square g)
    {i j : Fin b.N} (h : i ≠ j) :
    Summable (fun q ↦ ‖siteCoeff (fun z ↦ U z) q‖ * corrAbs f g (transfer i j q)) := by
  obtain ⟨C,hc⟩ := hu.bound
  have hs := (regular_summable (b := b) hf.abs hg.abs).mul_left (C / b.volume)
  refine hs.of_nonneg_of_le (fun q ↦ mul_nonneg (norm_nonneg _) (corrAbs_nonneg _ _ _))
    (fun q ↦ ?_)
  have ht (q : Wave) : corrAbs f g (transfer i j q) ≤
      pairs (fun x ↦ |f x|) (fun x ↦ |g x|) q := by
    rw [pairs_erase]
    refine le_trans ?_ (single_le_sum (f := fun k ↦ ∑ l ∈ univ.erase k,
      corrAbs f g (transfer k l q)) (fun _ _ ↦ sum_nonneg fun _ _ ↦ corrAbs_nonneg _ _ _)
        (mem_univ i))
    exact single_le_sum (f := fun l ↦ corrAbs f g (transfer i l q))
      (fun _ _ ↦ corrAbs_nonneg _ _ _) (mem_erase.mpr ⟨h.symm,mem_univ j⟩)
  have hv := b.vol_pos
  have hn := (abs_nonneg _).trans (hc q)
  have hm := (corrAbs_nonneg _ _ _).trans (ht q)
  rw [hu.symbol,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hv,
    abs_of_nonneg (mul_nonneg (green_nonneg _ _) hm)]
  refine (mul_le_mul (div_le_div_of_nonneg_right (hc q) hv.le) (ht q)
    (corrAbs_nonneg _ _ _) (div_nonneg hn hv.le)).trans_eq ?_
  ring

end CoulombBEC
