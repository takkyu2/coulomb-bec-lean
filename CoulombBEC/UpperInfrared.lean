module

public import CoulombBEC.OneSided

/-!
# Number bounds from a low frequency occupied mass, uniform in the box
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P u B : ℝ}

theorem sum_from_cost {ι : Type*} {f t : ι → ℝ} {K X : ℝ}
    (hn : ∀ i, 0 ≤ f i) (ht : ∀ i, 0 ≤ t i) (hu : 0 < u)
    (hX : Low t f u X) (hK : ∀ s : Finset ι, ∑ i ∈ s, t i * f i ≤ K)
    (s : Finset ι) : ∑ i ∈ s, f i ≤ X + K / u := by
  have h := remove_weight hn (b := fun _ ↦ 0) (fun _ ↦ le_rfl) ht hu hX (Y := 0)
    (by intro a ha; simp) (K := K) (by simpa only [sub_zero,abs_of_nonneg (hn _)] using hK) s
  simpa only [sub_zero,abs_of_nonneg (hn _),add_zero] using h

theorem Ground.number_from_low (h : Ground b ψ) (hd : 1 ≤ b.density) (hu : 0 < u)
    (hlow : Low (energy b.side) (outside ψ) (u^2) (b.volume * B)) :
    depleted b ψ ≤ B + (staticConstant/4) / u^2 := by
  have hc (s : Finset Wave) : ∑ p ∈ s, energy b.side p * outside ψ p ≤ kinetic b.side ψ := by
    rw [← h.1.outside_kinetic.tsum_eq]
    exact h.1.outside_kinetic.summable.sum_le_tsum s fun p _ ↦
      mul_nonneg (energy_nonneg _ _) (outside_nonneg _ _)
  apply (mul_le_mul_iff_right₀ b.vol_pos).mp
  refine le_of_tendsto h.depleted_sum (Eventually.of_forall fun s ↦ ?_)
  exact (sum_from_cost (outside_nonneg _) (energy_nonneg _) (sq_pos_of_pos hu) hlow
    (fun a ↦ (hc a).trans (uniform_kinetic h hd)) s).trans_eq (by ring)

def upperCost (u B P : ℝ) :=
  ((variationConstant + 2 * shellConstant * (B + (staticConstant/4) / u^2)) / P^3 +
    staticRate / P / 4) / u^2

/-- A one-sided estimate needs no bound on the low part of the reference. -/
theorem Ground.upper_from_low (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^4 ≤ b.density) (hu : 0 < u)
    (hlow : Low (energy b.side) (outside ψ) (u^2) (b.volume * B)) :
    depleted b ψ - boxSum b.side ≤ B + upperCost u B P := by
  have hn := h.number_from_low (scale_hd hP hd) hu hlow
  have hx := (balance_rate h hl hP hd).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add (le_refl variationConstant)
      (mul_le_mul_of_nonneg_left hn (mul_pos (by norm_num : (0:ℝ) < 2) shellConstant_pos).le))
      (pow_pos (zero_lt_one.trans_le hP) 3).le) b.vol_pos.le)
  let r := fun p ↦ max 0 (outside ψ p - reference b.side p)
  have hr : Low (energy b.side) r (u^2) (b.volume * B) := by
    intro s hs
    exact (sum_le_sum fun p _ ↦ max_le (outside_nonneg _ _)
      (sub_le_self _ (reference_nonneg _ _))).trans (hlow s hs)
  apply (mul_le_mul_iff_right₀ b.vol_pos).mp
  rw [mul_sub]
  refine le_of_tendsto (h.depleted_sum.sub (reference_hasSum b.side_pos))
    (Eventually.of_forall fun s ↦ ?_)
  have hc := weighted_count h hx (static_scale h hl hP hd)
  refine (sum_le_sum (s := s) fun p _ ↦ le_max_right (0:ℝ) (outside ψ p - reference b.side p)).trans ?_
  refine (sum_from_cost (fun p ↦ show 0 ≤ r p from le_max_left _ _)
    (energy_nonneg _) (sq_pos_of_pos hu) hr (fun a ↦ (sum_le_sum ?_).trans (hc a)) s).trans_eq ?_
  · intro p hp
    exact mul_le_mul_of_nonneg_left (max_le (abs_nonneg _) (le_abs_self _)) (energy_nonneg _ _)
  rw [upperCost,mul_add b.volume B,← mul_div_assoc]

end CoulombBEC
