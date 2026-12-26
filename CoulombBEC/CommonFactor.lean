module

public import CoulombBEC.DoubleInsertion

/-!
# Common positive factors and external configurations cancel from the replacement kernel
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {L L' U : Finset I} {w : I → A} {c : ℝ}
    {D P Q d p q : (I → A) → ℝ}

theorem insert_patch (hl : L ⊆ U) (hc : c ≠ 0)
    (hd : ∀ y, D (patch U w y) = c*d y)
    (hp : ∀ y, P (patch U w y) = c*p y) (x : I → A) (W : (I → A) → ℝ) :
    insertLaw L P D (patch U w x) W =
      insertLaw L p d x (fun y ↦ W (patch U w y)) := by
  have he (y : I → A) :
      W (patch L (patch U w x) y) * P (patch L (patch U w x) y) =
      c * (W (patch U w (patch L x y)) * p (patch L x y)) := by
    rw [patch_push hl,hp,mul_left_comm]
  have hf (y : I → A) :
      D (patch L (patch U w x) y) = c*d (patch L x y) := by rw [patch_push hl,hd]
  simp only [insertLaw,redraw,he,hf,← mul_expect]
  exact mul_div_mul_left _ _ hc

theorem pair_patch (hl : L ⊆ U) (hl' : L' ⊆ U) (hc : c ≠ 0)
    (hd : ∀ y, D (patch U w y) = c*d y)
    (hp : ∀ y, P (patch U w y) = c*p y)
    (hq : ∀ y, Q (patch U w y) = c*q y)
    (x : I → A) (W : (I → A) → (I → A) → (I → A) → ℝ) :
    pairInsert L L' D P Q W (patch U w x) =
      pairInsert L L' d p q (fun x y z ↦ W (patch U w x) (patch U w y) (patch U w z)) x := by
  simp only [pairInsert,insert_patch hl hc hd hp,insert_patch hl' hc hd hq]

theorem patch_transfer (hl : L ⊆ U) (hl' : L' ⊆ U)
    {Z z : (I → A) → ℝ} (hc : 0 ≤ c)
    (hd : ∀ y, D (patch U w y) = c*d y)
    (hp : ∀ y, P (patch U w y) = c*p y)
    (hq : ∀ y, Q (patch U w y) = c*q y)
    (hz : ∀ y, Z (patch U w y) = c*z y)
    (W : (I → A) → (I → A) → (I → A) → ℝ) (B : (I → A) → ℝ)
    (he : (𝔼 x, d x * pairInsert L L' d p q
      (fun x y z ↦ W (patch U w x) (patch U w y) (patch U w z)) x) ≤
        𝔼 x, B (patch U w x) * z x) :
    redraw U (fun x ↦ D x * pairInsert L L' D P Q W x) w ≤
      redraw U (fun x ↦ B x * Z x) w := by
  rcases hc.eq_or_lt with hh|hh
  · simp [redraw,hd,hz,← hh]
  have H := pair_patch hl hl' hh.ne' hd hp hq
  simp only [redraw,hd,hz,H,mul_assoc,mul_left_comm (B _) c,← mul_expect]
  exact mul_le_mul_of_nonneg_left he hc

end CoulombBEC
