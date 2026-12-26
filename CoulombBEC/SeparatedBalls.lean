module

public import CoulombBEC.FixedRates

/-!
# Local counting and cutoff functions for separated regions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ℓ R s : ℝ} {t : Finset Site} {x y z : Site}

def Spaced (ℓ R : ℝ) (t : Finset Site) : Prop :=
  ∀ x ∈ t, ∀ y ∈ t, x ≠ y → 2*R < siteRadius ℓ (x-y)

def hitsNear (ℓ R : ℝ) (t : Finset Site) (x : Site) :=
  ∑ z ∈ t, reached ℓ R (x-z)

theorem Spaced.unique (h : Spaced ℓ R t) (hl : 0 < ℓ)
    (hy : y ∈ t) (hz : z ∈ t) (h1 : siteRadius ℓ (x-y) ≤ R)
    (h2 : siteRadius ℓ (x-z) ≤ R) : y = z := by
  by_contra hn
  have he := siteRadius_sub hl y z x
  rw [radius_flip ℓ y x,radius_flip ℓ z x] at he
  linarith only [h y hy z hz hn,h1,h2,he]

theorem Spaced.single (h : Spaced ℓ R t) (hl : 0 < ℓ) (hy : y ∈ t)
    (h1 : siteRadius ℓ (x-y) ≤ R) {g : Site → ℝ}
    (hg : ∀ z ∈ t, g z ≠ 0 → siteRadius ℓ (x-z) ≤ R) :
    ∑ z ∈ t, g z = g y := by
  refine sum_eq_single_of_mem y hy fun z hz hne ↦ ?_
  by_contra hn
  exact hne (h.unique hl hz hy (hg z hz hn) h1)

theorem Spaced.count (h : Spaced ℓ R t) (hl : 0 < ℓ) (hr : s ≤ R) (x : Site) :
    hitsNear ℓ s t x ≤ 1 := by
  by_cases he : ∃ y ∈ t, siteRadius ℓ (x-y) ≤ s
  · obtain ⟨y,hy,hx⟩ := he
    rw [hitsNear,h.single hl hy (hx.trans hr)]
    · exact reached_le_one ..
    intro z _ hz
    exact (le_of_not_gt (fun ht ↦ hz (ite_eq_right (not_le.mpr ht)))).trans hr
  unfold hitsNear
  push Not at he
  refine le_trans ?_ zero_le_one
  exact le_of_eq (sum_eq_zero fun z hz ↦ ite_eq_right (not_le.mpr (he z hz)))

def cone (R r : ℝ) := max 0 (min 1 (2 - 8/R * r))
def shade (ℓ R : ℝ) (t : Finset Site) (x : Site) :=
  ∑ z ∈ t, cone R (siteRadius ℓ (x-z))

theorem cone_nn (R r : ℝ) : 0 ≤ cone R r := le_max_left _ _
theorem cone_le (R r : ℝ) : cone R r ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem cone_inside (hr : 8 ≤ R) {r : ℝ} (hx : r ≤ 1) : cone R r = 1 := by
  have hR : 0 < R := by linarith
  have he := (mul_le_of_le_one_right (div_pos (by norm_num : (0:ℝ)<8) hR).le hx).trans
    (div_le_one_of_le₀ hr hR.le)
  rw [cone,min_eq_left (by linarith only [he]),max_eq_right zero_le_one]

theorem cone_near (hr : 0 < R) {r : ℝ} (hx : cone R r ≠ 0) : r ≤ R/4 := by
  by_contra! h
  have he : 2 ≤ 8/R*r := by rw [div_mul_eq_mul_div,le_div_iff₀ hr]; linarith
  exact hx (max_eq_left (min_le_of_right_le (sub_nonpos.mpr he)))

theorem cone_slope (hr : 0 < R) {r u d : ℝ} (hd : 0 ≤ d) (hu : u ≤ r+d) :
    cone R r - cone R u ≤ 8/R * d := by
  have ha := div_pos (by norm_num : (0:ℝ)<8) hr
  have hx := mul_le_mul_of_nonneg_left hu ha.le
  have he := mul_nonneg ha.le hd
  unfold cone
  simp only [max_def,min_def]
  split_ifs <;> linarith

end CoulombBEC
