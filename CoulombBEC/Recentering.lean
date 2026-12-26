module

public import CoulombBEC.TransferDifference

/-!
# From one-label convolution differences to the slot discrepancy by common translation
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [AddCommGroup A]

def center (i : Fin N) : Equiv.Perm (Family N A) where
  toFun Y a := if a = i then Y i else Y a - Y i
  invFun Y a := if a = i then Y i else Y a + Y i
  left_inv Y := by
    funext a
    by_cases h : a = i <;> simp [h]
  right_inv Y := by
    funext a
    by_cases h : a = i <;> simp [h]

theorem center_change (Y : Family N A) (i : Fin N) (x : A) :
    change (center i Y) (i,x) + (fun _ ↦ Y i) = Y + Pi.single i x := by
  funext a
  by_cases h : a = i
  · simp [h,change,add_comm]
  simp [center,change,h]

variable [Fintype A] {f : Family N A → ℝ}

def cone (u : A → ℝ) (s : A) (f : Family N A → ℝ) (i : Fin N) (Y : Family N A) :=
  𝔼 x, u x * f (Y + Pi.single i (s+x))

theorem cone_eq (hf : ∀ Y x, f (Y+fun _ ↦ x) = f Y)
    (u : A → ℝ) (s : A) (i : Fin N) (Y : Family N A) :
    cone u s f i Y = slot (fun x ↦ u (x-s)) i f (center i Y) := by
  refine Fintype.expect_equiv (Equiv.addLeft s) _ _ fun x ↦ ?_
  simp only [show Equiv.addLeft s x = s+x from rfl,add_sub_cancel_left]
  rw [← center_change,hf]

theorem cone_gap (hf : ∀ Y x, f (Y+fun _ ↦ x) = f Y) (u : A → ℝ) (s : A) :
    (𝔼 i, 𝔼 Y, (cone u s f i Y - cone u 0 f i Y)^2) =
      gap u (fun x ↦ u (x-s)) f := by
  refine expect_congr rfl fun i _ ↦ Fintype.expect_equiv (center i) _ _ fun Y ↦ ?_
  simp only [cone_eq hf,sub_zero]
  exact sub_sq_comm ..

end Turn

end CoulombBEC
