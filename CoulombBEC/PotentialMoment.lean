module

public import CoulombBEC.PairCurrent
public import CoulombBEC.Angular

/-!
# Sum of the two-current commutator for point Coulomb interactions
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ℓ : ℝ} {F : Wave → ℝ}

theorem angular_sum (h : Summable F) (ℓ : ℝ) (p u : Wave) :
    Summable (fun q ↦ angular ℓ p (q + u) * F q) := by
  refine Summable.of_abs ((h.abs.mul_left (4 * energy ℓ p)).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun q ↦ ?_)
  rw [abs_mul, abs_of_nonneg (angular_bounds ℓ p _).1]
  exact mul_le_mul_of_nonneg_right (angular_bounds ℓ p _).2 (abs_nonneg _)

theorem curvature_sum (h : Summable F) (ℓ : ℝ) (p : Wave) :
    Summable (fun q ↦ curvature ℓ p q * F q) := by
  simpa only [curvature, sub_mul, add_mul, mul_assoc, add_zero, sub_eq_add_neg, neg_mul]
    using ((angular_sum h ℓ p p).add (angular_sum h ℓ p (-p))).sub
      ((angular_sum h ℓ p 0).mul_left 2)

theorem angular_reindex (h : Summable F) (ℓ : ℝ) (p u : Wave) :
    HasSum (fun q ↦ angular ℓ p q * F (q + u))
      (∑' q, angular ℓ p (q + -u) * F q) := by
  have hh := (Equiv.addRight u).hasSum_iff.mpr (angular_sum h ℓ p (-u)).hasSum
  simpa only [Function.comp_def, Equiv.coe_addRight, add_neg_cancel_right] using hh

theorem curvature_identity (h : Summable F) (ℓ : ℝ) (p : Wave) :
    HasSum (fun q ↦ angular ℓ p q * (F (q + p) + F (q - p) - 2 * F q))
      (∑' q, curvature ℓ p q * F q) := by
  have hh := ((angular_reindex h ℓ p p).add (angular_reindex h ℓ p (-p))).sub
    ((angular_sum h ℓ p 0).hasSum.mul_left 2)
  have hx := (curvature_sum h ℓ p).hasSum
  have he : (∑' q, curvature ℓ p q * F q) =
      ((∑' q, angular ℓ p (q + -p) * F q) + (∑' q, angular ℓ p (q + - -p) * F q) -
        2 * (∑' q, angular ℓ p (q + 0) * F q)) := by
    apply hx.unique
    convert ((angular_sum h ℓ p (-p)).hasSum.add
      (angular_sum h ℓ p (- -p)).hasSum).sub ((angular_sum h ℓ p 0).hasSum.mul_left 2) using 1
    ext q
    rw [curvature, neg_neg, add_zero, sub_eq_add_neg q]
    ring
  rw [he]
  convert hh using 1
  ext q
  rw [add_zero, sub_eq_add_neg q]
  ring

variable {b : Box} {ψ : Amp b.N}

theorem potential_moment (hf : Regular b.side ψ) (p : Wave) :
    interaction (green b.side) (current b.side p ψ) (current b.side p ψ) +
    interaction (green b.side) (current b.side (-p) ψ) (current b.side (-p) ψ) +
    interaction (green b.side) ψ (second b.side p ψ) +
    interaction (green b.side) (second b.side (-p) ψ) ψ =
    (∑' q, curvature b.side p q * pairs ψ ψ q) / (4 * (b.N : ℝ)) := by
  have h1 := interaction_summable b.side_pos (hf.current p) (hf.current p) (abs_green_le _)
  have h2 := interaction_summable b.side_pos (hf.current (-p)) (hf.current (-p)) (abs_green_le _)
  have h3 := Summable.of_abs (regular_summable hf (hf.second p))
  have h4 : Summable fun q ↦ green b.side q * pairs (second b.side (-p) ψ) ψ q := by
    simp_rw [pairs_swap (second _ _ _) ψ]
    exact Summable.of_abs (regular_summable hf (hf.second _))
  have hh := ((h1.hasSum.add h2.hasSum).add h3.hasSum).add h4.hasSum
  unfold interaction
  rw [← add_div, ← add_div, ← add_div]
  congr 1
  apply hh.unique
  convert curvature_identity (hf.pairs_sum hf b.side_pos) b.side p using 1
  ext q
  rw [← mul_add, ← mul_add, ← mul_add, current_pairs hf, angular, mul_assoc]

theorem deviation_nonneg (b : Box) (ψ : Amp b.N) : 0 ≤ deviation b ψ :=
  div_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _) b.vol_pos.le

theorem deviation_sum (b : Box) (ψ : Amp b.N) :
    (∑' q, |(structureFactor q ψ - 1) / energy b.side q|) = b.volume * deviation b ψ := by
  rw [deviation, mul_div_cancel₀ _ b.vol_pos.ne']

theorem pairs_zero (h : Ground b ψ) :
    pairs ψ ψ 0 = (b.N : ℝ) * (b.N - 1 : ℝ) := by
  have h0 : densityMode 0 ψ = (b.N : ℝ) • ψ := by
    ext x
    simp [densityMode]
  rw [pairs_eq h.1, h0, mass_scale, h.2.2.1]
  ring

theorem curvature_remainder (h : Ground b ψ) {p : Wave} (hp : p ≠ 0) :
    |(∑' q, curvature b.side p q * pairs ψ ψ q) / (4 * (b.N : ℝ)) -
      2 * energy b.side p * (b.N - 1 : ℝ)| ≤
      6 * energy b.side p ^ 2 * (b.volume * deviation b ψ) := by
  let t := energy b.side p
  let F := fun q ↦ curvature b.side p q * pairs ψ ψ q
  let H := fun q : Wave ↦ if q = 0 then F 0 else 0
  have hf := h.eigen.regular
  have hF : Summable F := curvature_sum (hf.pairs_sum hf b.side_pos) _ _
  have hH : HasSum H (F 0) := by simpa [H] using hasSum_ite_eq (0 : Wave) (F 0)
  have h0 : F 0 / (4 * (b.N : ℝ)) = 2 * energy b.side p * (b.N - 1 : ℝ) := by
    rw [show F 0 = curvature b.side p 0 * pairs ψ ψ 0 from rfl, curvature_zero b.side_pos hp,
      pairs_zero h]
    have := b.num_pos
    field_simp
    ring
  have hd := (coulomb_identity b.side_pos h.1 b.num_pos h.2.2.1).1
  have hs := (hF.hasSum.sub hH).div_const (4 * (b.N : ℝ))
  rw [← h0, ← sub_div, ← hs.tsum_eq, ← deviation_sum, ← tsum_mul_left]
  refine (abs_tsum hs.summable).trans (hs.summable.abs.tsum_le_tsum ?_ (hd.mul_left _))
  intro q
  by_cases hq : q = 0
  · simp [H, hq]
  have hn := b.num_pos
  have he := curvature_bound b.side_pos hp hq
  simp only [H, F, ite_eq_right hq, sub_zero, structure_identity h.1 hn h.2.2.1,
    abs_div, abs_mul, abs_of_pos hn, abs_of_pos (energy_pos b.side_pos hq),
    abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  have hq' := energy_pos b.side_pos hq
  rw [green] at he
  refine le_trans ?_ (le_of_eq (show (24 * t ^ 2 * (1 / energy b.side q)) *
    ((b.N : ℝ) * |structureFactor q ψ - 1|) / (4 * b.N) =
      6 * energy b.side p ^ 2 * (|structureFactor q ψ - 1| / energy b.side q) by
    unfold t; field_simp; ring))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)

end CoulombBEC
