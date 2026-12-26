module

public import CoulombBEC.CellSpacing

/-!
# A two-coordinate projection controls the area count of a pair of vertical sheets
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

variable {n : ℕ} [NeZero n] {Q : Type} [Fintype Q] {ℓ L : ℝ}

def CellChart (z : Q → Cell n) (color : Q → Bool) :=
  Function.Injective (fun q ↦ (color q,z q 0,z q 1))

theorem axis_hood (hℓ : 0 < ℓ) (hl : 1 ≤ ℓ/n) (a c : Cell n)
    (R : ℝ) (hr : siteRadius ℓ (meshSite a-meshSite c) ≤ R) (i : Fin 3) :
    c i ∈ Roof.hood (a i) ⌊R⌋₊ := by
  rw [Roof.in_hood,axisGap.near_iff]
  apply Nat.le_floor
  simpa using (lower_cell hℓ hl a c i).trans hr

theorem CellChart.area {z : Q → Cell n} {color : Q → Bool}
    (h : CellChart z color) (hℓ : 0 < ℓ) (hl : 1 ≤ ℓ/n) (hL : 50 ≤ L) :
    AreaCount ℓ L (fun q ↦ meshSite (z q)) := by
  classical
  refine ⟨by linarith,fun x R hr ↦ ?_⟩
  let S := univ.filter fun q ↦ siteRadius ℓ (x-meshSite (z q)) ≤ R
  simp only [reached,sum_boole]
  change (S.card : ℝ) ≤ L*R^2
  rcases S.eq_empty_or_nonempty with he|⟨q,hq⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  let r := ⌊2*R⌋₊
  let T := (univ : Finset Bool) ×ˢ (Roof.hood (z q 0) r ×ˢ Roof.hood (z q 1) r)
  have hu : S.card ≤ T.card := by
    refine card_le_card_of_injOn (fun i ↦ (color i,z i 0,z i 1)) ?_ h.injOn
    intro i hi
    have hd := radius_chain hℓ (meshSite (z q)) (meshSite (z i)) x
    rw [radius_flip _ _ x] at hd
    have ht := hd.trans ((add_le_add (mem_filter.mp hq).2 (mem_filter.mp hi).2).trans_eq
      (two_mul R).symm)
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨axis_hood hℓ hl _ _ _ ht 0,axis_hood hℓ hl _ _ _ ht 1⟩⟩
  have hh : S.card ≤ 2*((2*r+1)*(2*r+1)) := by
    unfold T at hu
    rw [card_product,card_product,card_univ,Fintype.card_bool] at hu
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Roof.hood_size ..) (Roof.hood_size ..)))
  have hh' : (S.card : ℝ) ≤ 2*((2*(r:ℝ)+1)*(2*(r:ℝ)+1)) := by exact_mod_cast hh
  have ht : (r:ℝ) ≤ 2*R := Nat.floor_le (by linarith)
  have hp : 2*(r:ℝ)+1 ≤ 5*R := by linarith
  have hg := pow_le_pow_left₀ (by positivity) hp 2
  linarith only [hh',hg,mul_le_mul_of_nonneg_right hL (sq_nonneg R)]

omit [Fintype Q] in
theorem cells_wide {z : Q → Cell n} (hℓ : 0 < ℓ)
    (hl : 2*L < ℓ/n) (hi : Function.Injective z) :
    WideSites ℓ L (fun q ↦ meshSite (z q)) := by
  intro i k he
  exact hl.trans_le (cell_apart hℓ (by positivity) le_rfl (hi.ne he))

end CoulombBEC
