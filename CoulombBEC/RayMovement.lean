module

public import CoulombBEC.ManagedRelays

/-!
# Inverse-square summability survives displacement in a tube and two arbitrary tag changes
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {L B ℓ : ℝ} {I F : Finset (Fin b.N)}

theorem rayWeight_cap (hl : 0 < ℓ) (x : Site) : rayWeight ℓ x ≤ 1 :=
  one_div_le_one_div_of_le zero_lt_one (one_le_pow₀
    (le_add_of_nonneg_right (radius_nn hl x))) |>.trans_eq (by simp)

theorem rayWeight_move (hl : 0 < ℓ) (hb : 0 ≤ B) {x y : Site}
    (he : siteRadius ℓ (y-x) ≤ B) :
    rayWeight ℓ x ≤ (1+B)^2 * rayWeight ℓ y := by
  have hh := siteRadius_add hl (y-x) x
  rw [sub_add_cancel] at hh
  have hx := radius_nn hl x
  have hy := radius_nn hl y
  have ha : 1+siteRadius ℓ y ≤ (1+B)*(1+siteRadius ℓ x) := by
    linarith only [hh,he,mul_nonneg hb hx]
  rw [rayWeight,rayWeight,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ha _

theorem rayCount_move (hb : 0 ≤ B) {X Y : Torus b.N}
    (he : ∀ i ∈ I, i ∉ F → siteRadius b.side (site Y i-site X i) ≤ B) (z : Site) :
    rayCount b I X z ≤ (1+B)^2 * rayCount b I Y z + F.card := by
  have h (i) (hi : i ∈ I) : rayWeight b.side (site X i-z) ≤
      (1+B)^2 * rayWeight b.side (site Y i-z) + (if i ∈ F then 1 else 0) := by
    by_cases hn : i ∈ F
    · rw [ite_eq_left hn]
      exact (rayWeight_cap b.side_pos _).trans
        (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (rayWeight_nn _ _)))
    rw [ite_eq_right hn,add_zero]
    exact rayWeight_move b.side_pos hb (by rw [sub_sub_sub_cancel_right]; exact he _ hi hn)
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (add_le_add le_rfl (Nat.cast_le.mpr (card_le_card (fun i hi ↦
    (mem_filter.mp hi).2))))

def movementPrice (B L : ℝ) := L + 8*cloudConstant 0 + (1+B)^2*L + 2

theorem movementPrice_ge (B : ℝ) (hl : 0 ≤ L) : L ≤ movementPrice B L := by
  have := cloudConstant_pos 0
  unfold movementPrice
  linarith only [this,mul_nonneg (sq_nonneg (1+B)) hl]

theorem moved_probes {X Y : Torus b.N} {t : Finset Space} (hl : 1 < b.side/2)
    (hd : 1 ≤ b.density) (hn : 0 ≤ L)
    (hc : F.card ≤ 2) (hxy : ∀ i ∉ F, site X i = site Y i) (z : Site)
    (hp : ∀ v ∈ t, |fieldIncrement b z v Y| ≤ L) (B : ℝ) (v : Space) (hv : v ∈ t) :
    |fieldIncrement b z v X| ≤ movementPrice B L := by
  have he := sparse_probes hl z v hxy
  have hs : (F.card:ℝ) ≤ 2 := by exact_mod_cast hc
  have hx := (cloudConstant_pos 0).le
  have ha := (div_le_self (mul_nonneg (Nat.cast_nonneg F.card)
    (mul_nonneg (by norm_num : (0:ℝ)≤4) hx)) hd)
  have hh := abs_add_le (fieldIncrement b z v X-fieldIncrement b z v Y) (fieldIncrement b z v Y)
  rw [sub_add_cancel] at hh
  unfold movementPrice
  linarith only [hh,he,ha,hp v hv,mul_le_mul_of_nonneg_right hs hx,mul_nonneg (sq_nonneg (1+B)) hn]

end CoulombBEC
