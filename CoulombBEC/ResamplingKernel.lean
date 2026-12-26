module

public import CoulombBEC.GroupResampling

/-!
# A comparison of normalised replacements without dividing by a possibly zero probability
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {L K : Finset I} {P D H G F q : (I → A) → ℝ} {a d r s : ℝ}

def insertLaw (L : Finset I) (P D : (I → A) → ℝ) (x : I → A)
    (q : (I → A) → ℝ) :=
  redraw L (fun y ↦ q y * P y) x / redraw L D x

structure Comparison (L K : Finset I) (P H G : (I → A) → ℝ) (a r : ℝ) : Prop where
  original : ∀ x, 0 ≤ P x
  active : ∀ x, 0 ≤ G x
  tags : 0 ≤ a
  reduce : ∀ q : (I → A) → ℝ, (∀ x, 0 ≤ q x) → Uses K q → ∀ x,
    RatioBand (redraw L (fun y ↦ q y * P y) x)
      (H x * (𝔼 y, q y * G y) * a) r

theorem div_shared {c x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    c*x / (c*y) ≤ x/y := by
  rcases eq_or_ne c 0 with h|h
  · simpa only [h,zero_mul,div_zero] using div_nonneg hx hy
  exact le_of_eq (mul_div_mul_left x y h)

theorem Comparison.bound (h : Comparison L K P H G a r) (hD : Comparison L K D H F d s)
    (x : I → A) (hq : ∀ x, 0 ≤ q x) (hu : Uses K q) :
    insertLaw L P D x q ≤
      (exp (r+s) * a / ((𝔼 y, F y) * d)) * (𝔼 y, q y * G y) := by
  have hh := hD.reduce (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ _ _ ↦ rfl) x
  simp only [one_mul] at hh
  have he := (h.reduce q hq hu x).div hh
  rw [insertLaw]
  refine he.upper.trans ?_
  have hp := mul_nonneg
    (Finset.expect_nonneg (s:=univ) fun y _ ↦ mul_nonneg (hq y) (h.active y)) h.tags
  have hd := mul_nonneg (Finset.expect_nonneg (s:=univ) fun y _ ↦ hD.active y) hD.tags
  rw [mul_assoc (H x),mul_assoc (H x)]
  refine (mul_le_mul_of_nonneg_left (div_shared hp hd) (exp_pos _).le).trans_eq ?_
  ring

theorem insert_mono {g : (I → A) → ℝ}
    (hp : ∀ x, 0 ≤ P x) (hd : ∀ x, 0 ≤ D x) (L : Finset I) (x : I → A)
    (hle : ∀ y, P y ≠ 0 → q y ≤ g y) :
    insertLaw L P D x q ≤ insertLaw L P D x g := by
  refine div_le_div_of_nonneg_right (redraw_le L x fun y ↦ ?_)
    (Finset.expect_nonneg fun _ _ ↦ hd _)
  by_cases h : P y = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (hle y h) (hp y)

theorem insert_scale (c : ℝ) (L : Finset I) (P D : (I → A) → ℝ) (x : I → A)
    (q : (I → A) → ℝ) :
    insertLaw L P D x (fun y ↦ c * q y) = c * insertLaw L P D x q := by
  simp only [insertLaw,mul_assoc,redraw_scale,mul_div_assoc]

theorem insert_nn (hp : ∀ x, 0 ≤ P x) (hd : ∀ x, 0 ≤ D x)
    (hq : ∀ x, 0 ≤ q x) (L : Finset I) (x : I → A) : 0 ≤ insertLaw L P D x q :=
  div_nonneg (Finset.expect_nonneg fun _ _ ↦ mul_nonneg (hq _) (hp _))
    (Finset.expect_nonneg fun _ _ ↦ hd _)

end CoulombBEC
