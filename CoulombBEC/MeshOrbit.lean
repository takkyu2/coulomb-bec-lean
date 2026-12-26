module

public import CoulombBEC.GridEndpoint

/-!
# Choosing one translated copy of a finite grid inside a strict Haar budget
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {m : ℕ+} {N : ℕ}

def orbit (m : ℕ+) (H : Torus N → ℝ) (X : Torus N) :=
  𝔼 Y : Sites N m, H (X+meshConfig Y)

theorem orbit_mean (m : ℕ+) {H : Torus N → ℝ} (h : Integrable H) :
    Integrable (orbit m H) ∧ (∫ X, orbit m H X) = ∫ X, H X := by
  have ht (Y : Sites N m) : Integrable (fun X ↦ H (X + meshConfig Y)) :=
    ((memLp_one_iff_integrable.mpr h).comp_measurePreserving
      (measurePreserving_add_right volume _)).integrable le_rfl
  have he : orbit m H = fun X ↦
      (∑ Y : Sites N m, H (X+meshConfig Y)) / (Fintype.card (Sites N m) : ℝ) := by
    funext X
    rw [orbit,expect_eq_sum_div_card,card_univ]
  rw [he]
  refine ⟨(integrable_finsetSum _ (fun Y _ ↦ ht Y)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ (fun Y _ ↦ ht Y)]
  simp only [integral_add_right_eq_self,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem orbit_pick (m : ℕ+) {H : Torus N → ℝ} (h : Integrable H)
    {C : ℝ} (hc : (∫ X, H X) < C) :
    ∃ X, meshLabels m.val X = 0 ∧ orbit m H X < C := by
  obtain ⟨X,hX⟩ : ∃ X, orbit m H X < C := by
    by_contra! hh
    have he := integral_mono (integrable_const C) (orbit_mean m h).1 hh
    rw [(orbit_mean m h).2] at he
    exact hc.not_ge (by simpa using he)
  let Z := -meshLabels m.val X
  refine ⟨X+meshConfig Z,by rw [meshLabels_add]; exact add_neg_cancel _,?_⟩
  apply lt_of_eq_of_lt _ hX
  refine Fintype.expect_equiv (Equiv.addLeft Z) _ _ fun Y ↦ ?_
  simp [add_assoc]

end Walk

end CoulombBEC
