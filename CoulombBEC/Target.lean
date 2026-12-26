module

public import CoulombBEC.TapFamily
public import CoulombBEC.Variation

/-!
# Normalized target law and the cost of the radial direction
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {f h v : J → ℝ}
    {N : ℕ} {ℓ : ℝ} {x : Axis N} {X : Torus N} {H : Torus N → J → ℝ}

def delivery (f h : J → ℝ) (y : J) :=
  Real.sqrt (f y) * Real.sqrt (1-h y) * (Real.sqrt (placedMass f h))⁻¹

theorem delivery_sq (hf : ∀ y, 0 ≤ f y) (hh : ∀ y, h y < 1) (hp : 0 < placedMass f h)
    (y : J) : delivery f h y ^2 = f y * (1-h y) / placedMass f h := by
  rw [delivery,mul_pow,mul_pow,inv_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (hf y),
    Real.sq_sqrt (sub_nonneg.mpr (hh y).le),div_eq_mul_inv]

theorem delivery_mass (hf : ∀ y, 0 ≤ f y) (hh : ∀ y, h y < 1) (hp : 0 < placedMass f h) :
    ∑ y, delivery f h y ^2 = 1 := by
  simp only [delivery_sq hf hh hp,← sum_div]
  exact div_self hp.ne'

theorem delivery_smooth (hh : ∀ y, BoxSmooth ℓ (fun Y ↦ H Y y))
    (ht : ∀ Y y, H Y y < 1) (hm : BoxSmooth ℓ (fun Y ↦ placedMass f (H Y)))
    (hp : ∀ Y, 0 < placedMass f (H Y)) (y : J) :
    BoxSmooth ℓ (fun Y ↦ delivery f (H Y) y) :=
  ((BoxSmooth.const ℓ (Real.sqrt (f y))).mul
    (((BoxSmooth.const ℓ 1).sub (hh y)).sqrt (fun Y ↦ sub_pos.mpr (ht Y y)))).mul
    ((hm.sqrt hp).inv (fun Y ↦ (Real.sqrt_pos.mpr (hp Y)).ne'))

theorem Varies.tangent_real {Q : Torus N → J → ℝ} {q : J → ℝ}
    (hq : ∀ y, Varies ℓ x X (fun Y ↦ Q Y y) (q y))
    (ht : ∀ Y, ∑ y, Q Y y ^ 2 = 1) : ∑ y, Q X y * q y = 0 := by
  have he := (Varies.total fun y ↦ (hq y).squares).equal (funext ht) (Varies.fixed 1)
  simp only [mul_assoc,← mul_sum] at he
  linarith only [he]

theorem norm_projection {q q' b : J → ℝ} {c d : ℝ} (he : ∑ i, q i * q' i = 0)
    (hd : ∀ i, d * q i + c * q' i = b i) :
    c ^ 2 * (∑ i, q' i ^ 2) ≤ ∑ i, b i^2 := by
  have hi (i : J) : b i^2 = (d*q i)^2 + 2 * d * c * (q i * q' i) + c^2 * q' i^2 := by
    rw [← hd]
    ring
  simp only [hi,sum_add_distrib,← mul_sum,he,mul_zero,add_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun i _ ↦ sq_nonneg _)

theorem delivery_cost (hl : 0 < ℓ) (hf : ∀ y, 0 ≤ f y)
    (hh : ∀ y, Varies ℓ x X (fun Y ↦ H Y y) (v y))
    (ht : ∀ Y y, H Y y < 1) (hm : BoxSmooth ℓ (fun Y ↦ placedMass f (H Y)))
    (hp : ∀ Y, 0 < placedMass f (H Y)) {q : J → ℝ}
    (hq : ∀ y, Varies ℓ x X (fun Y ↦ delivery f (H Y) y) (q y)) :
    placedMass f (H X) * (∑ y, q y^2) ≤ ∑ y, f y * (v y^2 / (1-H X y)) := by
  have he := Varies.tangent_real (Q:=fun Y ↦ delivery f (H Y)) hq
    (fun Y ↦ delivery_mass hf (ht Y) (hp Y))
  let D := fun Y ↦ Real.sqrt (placedMass f (H Y))
  let b := fun y ↦ Real.sqrt (f y) * (-v y / (2*Real.sqrt (1-H X y)))
  have hd (y) : axisD ℓ x D X * delivery f (H X) y + D X * q y = b y := by
    have hx := ((hm.sqrt hp).varies hl x X).times (hq y)
    have hg := (Varies.fixed (Real.sqrt (f y))).times
      (((Varies.fixed 1).minus (hh y)).root (sub_pos.mpr (ht X y)))
    have ht' : (fun Y ↦ Real.sqrt (placedMass f (H Y)) * delivery f (H Y) y) =
        fun Y ↦ Real.sqrt (f y) * Real.sqrt (1-H Y y) := by
      funext Y
      have := Real.sqrt_pos.mpr (hp Y)
      unfold delivery
      field_simp
    simpa only [zero_mul,zero_add,zero_sub] using hx.equal ht' hg
  have hb := norm_projection he hd
  rw [show D X^2 = placedMass f (H X) from Real.sq_sqrt (hp X).le] at hb
  refine hb.trans (sum_le_sum fun y _ ↦ ?_)
  have h0 := sub_pos.mpr (ht X y)
  unfold b
  rw [mul_pow,Real.sq_sqrt (hf y),div_pow,neg_sq,mul_pow,Real.sq_sqrt h0.le]
  apply mul_le_mul_of_nonneg_left _ (hf y)
  apply div_le_div_of_nonneg_left (sq_nonneg _) h0
  linarith only [h0]

end CoulombBEC
