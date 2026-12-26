module

public import CoulombBEC.TransferCut

/-!
# A uniform two-sided bound for individual replacements
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A] {K T : Kernel N A} {D B : ℝ} {f g : Family N A → ℝ}

theorem run_mono (hk : ∀ Y p, 0 ≤ K Y p) (h : ∀ Y, f Y ≤ g Y) (Y : Family N A) :
    run K f Y ≤ run K g Y := expect_le_expect fun _ _ ↦
  mul_le_mul_of_nonneg_left (h _) (hk _ _)

theorem run_nn (hk : ∀ Y p, 0 ≤ K Y p) (hf : ∀ Y, 0 ≤ f Y) (Y : Family N A) :
    0 ≤ run K f Y := Finset.expect_nonneg fun _ _ ↦ mul_nonneg (hk _ _) (hf _)

theorem run_square (hk : ∀ Y p, 0 ≤ K Y p) (f : Family N A → ℝ) (Y : Family N A) :
    (run K f Y)^2 ≤ total K Y * run K (fun z ↦ f z^2) Y :=
  mean_square_le _ (hk Y) (fun p ↦ f (change Y p))

namespace Controlled

variable (h : Controlled K D)
include h

theorem norm (hd : 0 ≤ D) (f : Family N A → ℝ) : rms (run K f) ≤ D*rms f := by
  apply rms_of_square (mul_nonneg hd (rms_nn _))
  rw [mul_pow,rms_sq,sq D,mul_assoc]
  have he (Y) : run K f Y^2 ≤ D * run K (fun z ↦ f z^2) Y :=
    (run_square h.nn f Y).trans (mul_le_mul_of_nonneg_right (h.row Y)
      (run_nn h.nn (fun z ↦ sq_nonneg (f z)) Y))
  apply (expect_le_expect (s:=univ) (fun Y _ ↦ he Y)).trans
  rw [← mul_expect,total_rev]
  apply mul_le_mul_of_nonneg_left _ hd
  rw [mul_expect]
  exact expect_le_expect fun Y _ ↦ mul_le_mul_of_nonneg_right (h.col Y) (sq_nonneg _)

theorem bilinear (hd : 0 ≤ D) (f g : Family N A → ℝ) :
    (𝔼 Y, f Y * run K g Y) ≤ rms f * (D*rms g) :=
  rms_pair_le le_rfl (h.norm hd g)

theorem twice (hd : 0 ≤ D) (ht : Controlled T D)
    (hf : rms f ≤ 2) (hg : rms g ≤ 2*B) :
    (𝔼 Y, f Y * run K (run T g) Y) ≤ 4*D^2*B := by
  have hh := mul_le_mul_of_nonneg_left
    ((ht.norm hd g).trans (mul_le_mul_of_nonneg_left hg hd)) hd
  exact (rms_pair_le hf ((h.norm hd _).trans hh)).trans_eq (by ring)

end Controlled

end Turn

end CoulombBEC
