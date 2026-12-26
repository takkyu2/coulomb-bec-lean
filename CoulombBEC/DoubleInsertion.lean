module

public import CoulombBEC.ResamplingKernel
public import CoulombBEC.CombinedTests

/-!
# Comparing two replacements through the same proposal ensemble
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    {L K L' K' : Finset I}
    {P P' D H H' G G' F F' q : (I → A) → ℝ} {a d r s a' d' r' s' : ℝ}

def pairInsert (L L' : Finset I) (D P P' : (I → A) → ℝ)
    (W : (I → A) → (I → A) → (I → A) → ℝ) (x : I → A) :=
  insertLaw L P D x (fun y ↦ insertLaw L' P' D x (W x y))

def insertRate (F : (I → A) → ℝ) (a d r s : ℝ) :=
  exp (r+s) * a / ((𝔼 y, F y) * d)

omit [Nonempty A] in
theorem insertRate_nn (hf : ∀ x, 0 ≤ F x) (ha : 0 ≤ a) (hd : 0 ≤ d) (r s : ℝ) :
    0 ≤ insertRate F a d r s := div_nonneg (mul_nonneg (exp_pos _).le ha)
      (mul_nonneg (Finset.expect_nonneg fun x _ ↦ hf x) hd)

theorem Comparison.twice (h : Comparison L K P H G a r) (hD : Comparison L K D H F d s)
    (h' : Comparison L' K' P' H' G' a' r') (hD' : Comparison L' K' D H' F' d' s')
    (hs : Uses K G) (ht : Uses K' G') (hd : Disjoint K K')
    (hq : ∀ x, 0 ≤ q x) (hu : Uses (K ∪ K') q)
    (W : (I → A) → (I → A) → (I → A) → ℝ)
    (hw : ∀ x y z, D x ≠ 0 → P y ≠ 0 → P' z ≠ 0 → W x y z ≤ q (patch K z y))
    (x : I → A) (hx : D x ≠ 0) :
    pairInsert L L' D P P' W x ≤ insertRate F a d r s * insertRate F' a' d' r' s' *
      (𝔼 w, q w * (G w * G' w)) := by
  have he (y) (hy : P y ≠ 0) : insertLaw L' P' D x (W x y) ≤
      insertRate F' a' d' r' s' * foldTest K G' q y := by
    refine le_trans (insert_mono h'.original hD'.original L' x
      (g:=fun z ↦ q (patch K z y)) (fun z hz ↦ hw x y z hx hy hz)) ?_
    exact h'.bound hD' x (fun _ ↦ hq _) (hu.rest y)
  refine (insert_mono h.original hD.original L x he).trans ?_
  rw [insert_scale]
  refine (mul_le_mul_of_nonneg_left (h.bound hD x (fold_nn h'.active hq K)
    (fold_uses K G' q)) (insertRate_nn hD'.active h'.tags hD'.tags r' s')).trans_eq ?_
  rw [fold_mean hs ht hd]
  unfold insertRate
  ring

end CoulombBEC
