module

public import CoulombBEC.JointMarginal
public import CoulombBEC.Sites

/-!
# Joint-density estimate for general position multipliers by Plancherel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {I : Finset (Fin N)} {U F : FieldFn N} {ψ : Amp N} {C : ℝ}

def readsLabels (I : Finset (Fin N)) (U : FieldFn N) :=
  ∀ i ∉ I, ∀ X z, U (X + place i z) = U X

theorem readsLabels.carried {p : Config N} (h : readsLabels I U) (hp : fc U p ≠ 0) :
    carried I p := by
  intro i hi
  have he (z : Site) : waveFn (p i) z = 1 := by
    have hu := fc_translate U (place i z) p
    rw [show (fun X ↦ U (X + place i z)) = U from funext (fun X ↦ h i hi X z),
      character_place] at hu
    exact mul_right_cancel₀ hp (hu.symm.trans (one_mul _).symm)
  have hh := wave_integral (p i)
  simp only [he,integral_const,probReal_univ,one_smul] at hh
  by_contra ha
  simp [ha] at hh

theorem RealWave.product_fc (h : RealWave F ψ) (hu : MemLp U 2 volume) (x : Config N) :
    HasSum (fun k ↦ fc U k * (ψ (x-k) : ℂ)) (fc (fun X ↦ U X * F X) x) := by
  have hh := fourier_prod (h.conjugate.move (-x)).lp hu
  simp only [(h.conjugate.move (-x)).formula,Complex.conj_ofReal,CoulombBEC.move,CoulombBEC.reflect] at hh
  simp only [neg_add_rev,neg_neg,map_mul,Complex.conj_conj] at hh
  convert hh using 1
  · funext k
    simp only [sub_eq_add_neg]
    ring
  · rw [fc]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    simp only [character_neg]
    ring

theorem DensityCap.finite (hc : DensityCap ψ I C) (hψ : Square ψ)
    (s : Finset (Config N)) (c : State N) (hh : ∀ i ∈ s, carried I i) :
    HasSum (fun x ↦ ‖∑ k ∈ s, c k * (ψ (x-k) : ℂ)‖^2)
      (mass (probe s Neg.neg (realPart c) ψ) + mass (probe s Neg.neg (imagPart c) ψ)) ∧
    mass (probe s Neg.neg (realPart c) ψ) + mass (probe s Neg.neg (imagPart c) ψ) ≤
      C * ∑ k ∈ s, ‖c k‖^2 := by
  have he (d : Amp N) : Square (probe s Neg.neg d ψ) :=
    Square.sum s fun i _ ↦ (show Square (move (-i) ψ) from hψ.move (-i)).scalar _
  have hl (d : Amp N) : HasSum (fun x ↦ probe s Neg.neg d ψ x ^ 2)
      (mass (probe s Neg.neg d ψ)) := Summable.hasSum (he d)
  have hu (i) (hi : i ∈ s) : carried I (-i) := fun j hj ↦ by simp [hh i hi j hj]
  have ht (d : Amp N) := hc s Neg.neg (neg_injective.injOn) hu d
  have hr (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  refine ⟨((hl (realPart c)).add (hl (imagPart c))).congr_fun fun x ↦ ?_,?_⟩
  · simp only [hr,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,neg_zero,add_zero,zero_add,probe,
      Finset.sum_apply,Pi.smul_apply,realPart,imagPart,smul_eq_mul,move,sub_eq_add_neg]
  · simpa only [hr,sum_add_distrib,mul_add,realPart,imagPart] using
      add_le_add (ht (realPart c)) (ht (imagPart c))

theorem DensityCap.multiply (hc : DensityCap ψ I C) (hC : 0 ≤ C) (hF : RealWave F ψ)
    (hu : MemLp U 2 volume) (hU : readsLabels I U)
    (hv : MemLp (fun X ↦ U X * F X) 2 volume) :
    normSq (fun X ↦ U X * F X) ≤ C * normSq U := by
  classical
  rw [← (fourier_mass hv).tsum_eq]
  refine Real.tsum_le_of_sum_le (fun x ↦ sq_nonneg _) fun t ↦ ?_
  have he (x) := hF.product_fc hu x
  have ht := tendsto_finsetSum t (fun x _ ↦ (he x).norm.pow 2)
  refine le_of_tendsto' ht fun s ↦ ?_
  let a := s.filter (fun i ↦ fc U i ≠ 0)
  have hh (i) (hi : i ∈ a) : carried I i := hU.carried (mem_filter.mp hi).2
  have hf : Square ψ := by
    have hs := (fourier_mass hF.lp).summable
    simpa [Square,hF.formula] using hs
  obtain ⟨hs,hb⟩ := hc.finite hf a (fc U) hh
  have hr (x : Config N) : ∑ k ∈ a, fc U k * (ψ (x-k) : ℂ) =
      ∑ k ∈ s, fc U k * (ψ (x-k) : ℂ) := by
    refine sum_subset (filter_subset _ _) fun k hk ha ↦ ?_
    simp only [a,mem_filter,hk,true_and,not_not] at ha
    rw [ha,zero_mul]
  simp only [hr] at hs
  refine (hs.summable.sum_le_tsum t (fun _ _ ↦ sq_nonneg _)).trans
    (hs.tsum_eq.trans_le (hb.trans (mul_le_mul_of_nonneg_left ?_ hC)))
  exact ((fourier_mass hu).summable.sum_le_tsum a
    (fun _ _ ↦ sq_nonneg _)).trans_eq (fourier_mass hu).tsum_eq

theorem DensityCap.event (hc : DensityCap ψ I C) (hC : 0 ≤ C) (hF : RealWave F ψ)
    {A : Set (Torus N)} (ha : MeasurableSet A)
    (hA : ∀ i ∉ I, ∀ X z, X + place i z ∈ A ↔ X ∈ A) :
    (∫ X in A, ‖F X‖^2) ≤ C * volume.real A := by
  let g := A.indicator (fun _ ↦ (1:ℂ))
  have h1 : MemLp (fun _ : Torus N ↦ (1:ℂ)) 2 volume := memLp_const _
  have hg : readsLabels I g := by
    intro i hi X z
    by_cases hx : X ∈ A
    · simp [g,hx,(hA i hi X z).mpr hx]
    · simp [g,hx,mt (hA i hi X z).mp hx]
  have he : (fun X ↦ g X * F X) = A.indicator F := by
    ext X
    by_cases hx : X ∈ A <;> simp [g,hx]
  have hh := hc.multiply hC hF (h1.indicator ha.nullMeasurableSet) hg (by rw [he]; exact hF.lp.indicator ha.nullMeasurableSet)
  have hn (U : FieldFn N) : normSq (A.indicator U) = ∫ X in A, ‖U X‖^2 := by
    rw [normSq,← integral_indicator ha]
    refine integral_congr_ae (ae_of_all _ fun X ↦ ?_)
    by_cases hx : X ∈ A <;> simp [hx]
  rw [he,hn] at hh
  simpa [g,hn] using hh

end CoulombBEC
