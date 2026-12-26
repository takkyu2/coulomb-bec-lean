module

public import CoulombBEC.Model

/-!
# The kinetic form domain, translations and density operators
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {ψ φ : Amp N}

section Series
variable {α : Type*} {f g : α → ℝ}

theorem abs_tsum (h : Summable f) : |∑' x, f x| ≤ ∑' x, |f x| := by
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h.norm

theorem product_summable (hf : Summable (fun x ↦ f x ^ 2))
    (hg : Summable (fun x ↦ g x ^ 2)) : Summable fun x ↦ f x * g x := by
  refine Summable.of_abs ((hf.add hg).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ ?_)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f x + g x), sq_nonneg (f x), sq_nonneg (g x)],
    by nlinarith [sq_nonneg (f x - g x), sq_nonneg (f x), sq_nonneg (g x)]⟩

theorem sq_sum_bound (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

theorem sq_sub_bound (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

theorem abs_product_bound (a b : ℝ) : 2 * |a * b| ≤ a ^ 2 + b ^ 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem shift_series {G : Type*} [AddGroup G] {f : G → ℝ}
    (hf : Summable f) (v : G) : Summable (fun x ↦ f (x + v)) :=
  (Equiv.addRight v).summable_iff.mpr hf

theorem tsum_shift {G : Type*} [AddGroup G] (f : G → ℝ) (v : G) :
    ∑' x, f (x + v) = ∑' x, f x := (Equiv.addRight v).tsum_eq _

theorem tsum_neg {G : Type*} [AddGroup G] (f : G → ℝ) :
    ∑' x, f (-x) = ∑' x, f x := (Equiv.neg G).tsum_eq _

end Series

theorem Domain.zero (ℓ : ℝ) (N : ℕ) : Domain ℓ (0 : Amp N) := by simp [Domain]

theorem Domain.scalar (hψ : Domain ℓ ψ) (c : ℝ) : Domain ℓ (c • ψ) := by
  constructor
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_pow] using hψ.1.mul_left (c ^ 2)
  · convert hψ.2.mul_left (c ^ 2) using 1
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    ring

theorem Domain.add (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) : Domain ℓ (ψ + φ) := by
  constructor
  · exact ((hψ.1.add hφ.1).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun x ↦ sq_sum_bound _ _)
  · refine ((hψ.2.add hφ.2).mul_left 2).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)) fun x ↦ ?_
    rw [Pi.add_apply, ← mul_add (free ℓ x), mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (sq_sum_bound _ _) (free_nonneg _ _)

theorem Domain.neg (hψ : Domain ℓ ψ) : Domain ℓ (-ψ) := by
  simpa only [neg_one_smul] using hψ.scalar (-1)

theorem Domain.sub (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) : Domain ℓ (ψ - φ) := by
  simpa only [sub_eq_add_neg] using hψ.add hφ.neg

theorem Domain.sum {ι : Type*} (s : Finset ι) {f : ι → Amp N}
    (hf : ∀ i ∈ s, Domain ℓ (f i)) : Domain ℓ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Domain.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

theorem Domain.shift (hψ : Domain ℓ ψ) (v : Config N) :
    Domain ℓ (fun x ↦ ψ (x + v)) := by
  refine ⟨shift_series hψ.1 v, ?_⟩
  have h := ((shift_series hψ.2 v).mul_left 2).add
    ((shift_series hψ.1 v).mul_left (2 * free ℓ v))
  refine h.of_nonneg_of_le (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)) fun x ↦ ?_
  have hle : free ℓ x ≤ 2 * free ℓ (x + v) + 2 * free ℓ v := by
    simpa only [add_sub_cancel_right] using free_sub_le ℓ (x + v) v
  rw [← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

theorem Domain.reflect (hψ : Domain ℓ ψ) : Domain ℓ (fun x ↦ ψ (-x)) := by
  constructor
  · exact (Equiv.neg _).summable_iff.mpr hψ.1
  · have h : Summable fun x ↦ free ℓ (-x) * ψ (-x) ^ 2 :=
      (Equiv.neg _).summable_iff.mpr hψ.2
    simpa only [free_neg] using h

theorem Domain.density (hψ : Domain ℓ ψ) (p : Wave) : Domain ℓ (densityMode p ψ) := by
  have he : densityMode p ψ = ∑ i, (fun x ↦ ψ (x + -kick i p)) := by
    ext x; simp [densityMode, sub_eq_add_neg]
  rw [he]
  exact Domain.sum _ (fun i _ ↦ hψ.shift _)

theorem Domain.corr_sum (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) (v : Config N) :
    Summable (fun x ↦ ψ x * φ (x + v)) := product_summable hψ.1 (shift_series hφ.1 v)

theorem Domain.weighted (hψ : Domain ℓ ψ) :
    Summable fun x ↦ (1 + free ℓ x) * ψ x ^ 2 := by
  simp_rw [add_mul, one_mul]
  exact hψ.1.add hψ.2

theorem Domain.particle (hψ : Domain ℓ ψ) (i : Fin N) :
    Summable fun x ↦ (1 + energy ℓ (x i)) * ψ x ^ 2 :=
  hψ.weighted.of_nonneg_of_le (fun x ↦ mul_nonneg (by have := energy_nonneg ℓ (x i); positivity)
    (sq_nonneg _)) (fun x ↦ mul_le_mul_of_nonneg_right
      (by gcongr; exact energy_le_free _ _ _) (sq_nonneg _))

def particleCost (ℓ : ℝ) (ψ : Amp N) (i : Fin N) :=
  ∑' x, (1 + energy ℓ (x i)) * ψ x ^ 2

theorem particleCost_nonneg (ℓ : ℝ) (ψ : Amp N) (i : Fin N) :
    0 ≤ particleCost ℓ ψ i := tsum_nonneg fun x ↦
  mul_nonneg (add_nonneg zero_le_one (energy_nonneg ℓ (x i))) (sq_nonneg _)

theorem Domain.sum_cost (hψ : Domain ℓ ψ) :
    ∑ i : Fin N, particleCost ℓ ψ i = N * mass ψ + kinetic ℓ ψ := by
  unfold particleCost mass kinetic
  rw [← Summable.tsum_finsetSum (fun i _ ↦ hψ.particle i), ← tsum_mul_left,
    ← (hψ.1.mul_left (N : ℝ)).tsum_add hψ.2]
  refine tsum_congr fun x ↦ ?_
  rw [← sum_mul, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, add_mul, free]

theorem Domain.point_le (hψ : Domain ℓ ψ) (x : Config N) : ψ x ^ 2 ≤ mass ψ :=
  hψ.1.le_tsum x (fun _ _ ↦ sq_nonneg _)

theorem Domain.mass_pos (hψ : Domain ℓ ψ) (hne : ψ ≠ 0) : 0 < mass ψ := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  exact (sq_pos_of_ne_zero hx).trans_le (hψ.point_le x)

theorem corr_self_zero (ψ : Amp N) : corr ψ ψ 0 = mass ψ := by simp [corr, mass, sq]

theorem corr_neg (ψ φ : Amp N) (v : Config N) : corr ψ φ (-v) = corr φ ψ v := by
  unfold corr
  rw [← tsum_shift (fun x ↦ ψ x * φ (x + -v)) v]
  exact tsum_congr fun x ↦ by simp [mul_comm]

theorem corr_bound (hψ : Domain ℓ ψ) (v : Config N) :
    |corr ψ ψ v| ≤ mass ψ := by
  apply le_trans (abs_tsum (hψ.corr_sum hψ v))
  have hshift := shift_series hψ.1 v
  have h := ((hψ.corr_sum hψ v).abs.mul_left 2).tsum_le_tsum
    (fun x ↦ abs_product_bound (ψ x) (ψ (x + v))) (hψ.1.add hshift)
  rw [tsum_mul_left, hψ.1.tsum_add hshift, tsum_shift (fun x ↦ ψ x ^ 2)] at h
  unfold mass
  linarith

end CoulombBEC
