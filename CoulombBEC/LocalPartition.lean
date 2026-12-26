module

public import CoulombBEC.PhysicalTrial

/-!
# A positive continuous partition on a finite cover of the torus
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}

structure SiteCover (δ : ℝ) (a : J → Site) (W : J → Site → ℝ) : Prop where
  cont : ∀ y, Continuous (W y)
  nn : ∀ y x, 0 ≤ W y x
  core : ∀ y, 0 < W y (a y)
  near : ∀ y x, W y x ≠ 0 → dist x (a y) < δ
  total : ∀ x, ∑ y, W y x = 1

theorem site_cover (hd : 0 < δ) :
    ∃ s : Finset Site, ∃ W : s → Site → ℝ, SiteCover δ (fun y : s ↦ (y:Site)) W := by
  have hc : Set.univ ⊆ ⋃ z : Site, Metric.ball z δ :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hd⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun z ↦ Metric.ball z δ)
    (fun _ ↦ Metric.isOpen_ball) hc
  let w (y : s) (x : Site) := max (δ-dist x (y:Site)) 0
  have hw (y : s) : Continuous (w y) := by unfold w; fun_prop
  have hn (y : s) (x : Site) : 0 ≤ w y x := le_max_right _ _
  let M (x : Site) := ∑ y, w y x
  have ht : Continuous M := continuous_finsetSum univ fun y _ ↦ hw y
  have hm (x : Site) : 0 < M x := by
    have he := hs (Set.mem_univ x)
    simp only [Set.mem_iUnion,Metric.mem_ball] at he
    obtain ⟨z,hz,hx⟩ := he
    let u : s := ⟨z,hz⟩
    have h : 0 < w u x := lt_of_lt_of_le (sub_pos.mpr hx) (le_max_left _ _)
    exact h.trans_le (single_le_sum (f:=fun y ↦ w y x) (fun y _ ↦ hn y x) (mem_univ u))
  refine ⟨s,fun y x ↦ w y x / M x,fun y ↦ (hw y).div ht (fun x ↦ (hm x).ne'),
    fun y x ↦ div_nonneg (hn _ _) (hm x).le,?_,?_,?_⟩
  · intro y
    exact div_pos (by simp [w,hd]) (hm _)
  · intro y x h
    by_contra! he
    exact h (by simp [w,max_eq_right (sub_nonpos.mpr he)])
  · intro x
    rw [← sum_div]
    exact div_self (hm x).ne'

end CoulombBEC
