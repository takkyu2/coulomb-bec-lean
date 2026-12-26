module

public import CoulombBEC.PathLimit

/-!
# Total variation convergence under spatial refinement on every fixed time grid
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators
variable {b : Box} {F : FieldFn b.N} {s E ρ M δ : ℝ} {n : ℕ} {m : ℕ+}
    {u : Sites b.N m → ℝ}

theorem endPair_grid (hu : GridEndpoint u) (X : History b.N n) :
    endPair (meshLift u) X = u (roundPath m X 0) * u (roundPath m X (Fin.last (n+1))) := by
  simp only [endPair,meshLift,stepLift,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hu.pos _),roundPath]

theorem capDensity_int (hs : 0 < s) (hr : 0 < ρ)
    (hf : MemLp F 2 volume) :
    Integrable (fun X : History b.N n ↦ cappedKernel b E s ρ X * endPair F X) := by
  have hh := cappedKernel_cont (n:=n) b E hs hr
  obtain ⟨C,hc⟩ := isCompact_univ.bddAbove_image hh.norm.continuousOn
  exact (endPair_int hf).bdd_mul hh.aestronglyMeasurable (c:=C)
    (ae_of_all _ fun X ↦ hc (Set.mem_image_of_mem _ (Set.mem_univ X)))

theorem pathSpace_pointwise (hs : 0 < s) (hu : GridEndpoint u)
    (hM : ∀ X : History b.N n, cappedKernel b E s ρ X ≤ M)
    (h : ∀ X : History b.N n, |cappedKernel b E s ρ (expandPath (roundPath m X)) -
      cappedKernel b E s ρ X| ≤ δ) (X : History b.N n) :
    |cappedKernel b E s ρ X * endPair F X - ensemble b E s ρ u (roundPath m X)| ≤
      δ * endPair F X + M * |endPair (meshLift u) X - endPair F X| := by
  rw [grid_as_kernel,← endPair_grid hu]
  let v := cappedKernel b E s ρ (expandPath (roundPath m X))
  refine (abs_sub_le _ (v * endPair F X) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (endPair_nn F X),
    abs_of_nonneg (show 0 ≤ v from capKernel_nn b E ρ hs _),abs_sub_comm _ v,
    abs_sub_comm (endPair F X)]
  exact add_le_add (mul_le_mul_of_nonneg_right (h _) (endPair_nn ..))
    (mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))

theorem pathSpace_error (hs : 0 < s) (hr : 0 < ρ) (hf : MemLp F 2 volume)
    (hn : normSq F = 1) (hu : GridEndpoint u) (hu' : rms u = 1) (hd : 0 < δ)
    (hm : 0 ≤ M) (hM : ∀ X : History b.N n, cappedKernel b E s ρ X ≤ M)
    (h : ∀ X : History b.N n, |cappedKernel b E s ρ (expandPath (roundPath m X)) -
      cappedKernel b E s ρ X| ≤ δ) (hv : waveSize (meshLift u - F) ≤ δ)
    (A : Set (History b.N n)) :
    |(∫ X in A, cappedKernel b E s ρ X * endPair F X) -
      ∫ X in A, ensemble b E s ρ u (roundPath m X)| ≤ (1+2*M)*δ := by
  have hU : normSq (meshLift u) = 1 := by rw [← waveSize_sq,meshLift_size,hu',one_pow]
  have hi := capDensity_int (E:=E) (n:=n) hs hr hf
  have hj := (history_mesh m b.N n).int (ensemble b E s ρ u)
  have hk := (endPair_int (n:=n) hf).const_mul δ
  have hw := ((endPair_int (n:=n) (meshLift_lp u)).sub (endPair_int hf)).abs.const_mul M
  rw [← integral_sub hi.integrableOn hj.integrableOn]
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_le_integral (hi.sub hj).abs
    (ae_of_all _ fun _ ↦ abs_nonneg _)).trans ?_
  refine (integral_mono (hi.sub hj).abs (hk.add hw) (pathSpace_pointwise hs hu hM h)).trans ?_
  simp only [Pi.add_apply,Pi.sub_apply]
  erw [integral_add hk hw,integral_const_mul,integral_const_mul]
  have ha := mul_le_mul_of_nonneg_left (endPair_bound (n:=n) hf hn) hd.le
  have hb := mul_le_mul_of_nonneg_left
    (endPair_diff (n:=n) (meshLift_lp u) hf hU hn hd hv) hm
  refine (add_le_add ha hb).trans_eq ?_
  ring

end CoulombBEC
