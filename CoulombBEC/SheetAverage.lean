module

public import CoulombBEC.MeshCenters

/-!
# Averaging translated profiles on the continuum and on a finer lattice
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

variable {I : Type} [Fintype I] [Nonempty I] {n : ℕ} [NeZero n] {m : ℕ+}

def sheet (u : Site → ℝ) (a : I → Cell n) (z : Site) := 𝔼 i, moved u (meshSite (a i)) z

theorem moved_cont (hu : Continuous u) (s : Site) : Continuous (moved u s) :=
  hu.comp (continuous_id.sub continuous_const)

omit [Nonempty I] in
theorem sheet_cont (hu : Continuous u) (a : I → Cell n) : Continuous (sheet u a) := by
  unfold sheet
  simp only [expect_eq_sum_div_card]
  exact (continuous_finsetSum univ fun i _ ↦ moved_cont hu (meshSite (a i))).div_const _

theorem sheet_total (hu : Continuous u) (a : I → Cell n) :
    (∫ z,sheet u a z) = ∫ z,u z := by
  have hi (i : I) : Integrable (moved u (meshSite (a i))) :=
    (moved_cont hu _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [sheet,expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun i _ ↦ hi i),← expect_eq_sum_div_card]
  simp only [moved,sub_eq_add_neg,integral_add_right_eq_self,Finset.expect_const univ_nonempty]

theorem sheet_mean (hd : n ∣ m.val) (a : I → Cell n) (u : Site → ℝ) :
    normalizer m (sheet u a) = normalizer m u := by
  simp only [normalizer,raw,sheet]
  rw [expect_comm]
  exact (expect_congr rfl (fun i _ ↦ moved_mean hd (a i) u)).trans
    (Finset.expect_const univ_nonempty _)

theorem sheet_normalized (hd : n ∣ m.val) (a : I → Cell n) (u : Site → ℝ) (x : Cell m.val) :
    normalized m (sheet u a) x = 𝔼 i, normalized m (moved u (meshSite (a i))) x := by
  simp only [normalized,sheet_mean hd,moved_mean hd,raw,sheet,mul_expect]

end Fluct

end CoulombBEC
