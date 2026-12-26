module

public import CoulombBEC.RealSquares
public import CoulombBEC.PopulationCut

/-!
# Single-slot averages and action on real symmetric families
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def Bosonic (f : Family N A → ℝ) :=
  ∀ (σ : Equiv.Perm (Fin N)) (Y : Family N A), f (Y ∘ σ) = f Y

variable [Fintype A]

def slot (u : A → ℝ) (i : Fin N) (f : Family N A → ℝ) (Y : Family N A) :=
  𝔼 x, u x * f (change Y (i,x))

def action (u v : A → ℝ) (i : Fin N) (f : Family N A → ℝ) (Y : Family N A) :=
  v (Y i) * slot u i f Y

def kappa (N : ℕ) (u : A → ℝ) := square u / N

theorem shift_action (u v : A → ℝ) (f : Family N A → ℝ) (Y : Family N A) :
    shift u v f Y = 𝔼 i, action u v i f Y := by
  rw [shift,run,avg_pair]
  simp only [toll,action,slot,mul_expect,mul_assoc]

theorem slot_flat (u : A → ℝ) (i : Fin N) (f : Family N A → ℝ) (Y : Family N A) (x : A) :
    slot u i f (change Y (i,x)) = slot u i f Y := by
  simp [slot,change]

theorem shift_adjoint (u v : A → ℝ) (f g : Family N A → ℝ) :
    bracket f (shift u v g) = bracket (shift v u f) g := by
  rw [bracket,shift,runs,reverse_all]; rfl

theorem shift_add (u v : A → ℝ) (f g : Family N A → ℝ) :
    shift u v (f+g) = shift u v f + shift u v g := by
  funext Y
  simp only [shift,run,Pi.add_apply,mul_add,expect_add_distrib]

theorem shift_sub (u v : A → ℝ) (f g : Family N A → ℝ) :
    shift u v (f-g) = shift u v f - shift u v g := by
  funext Y
  simp only [shift,run,Pi.sub_apply,mul_sub,expect_sub_distrib]

theorem shift_scale (u v : A → ℝ) (a : ℝ) (f : Family N A → ℝ) :
    shift u v (a • f) = a • shift u v f := by
  funext Y
  simp only [shift,run,Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← mul_expect]

theorem kappa_nn (N : ℕ) (u : A → ℝ) : 0 ≤ kappa N u :=
  div_nonneg (square_nn u) (by positivity)

theorem kappa_max (N : ℕ) {u : A → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ x, 0 ≤ u x) (hb : ∀ x, u x ≤ K) (hm : (𝔼 x,u x) ≤ 1) :
    kappa N u ≤ K / N := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    square u ≤ 𝔼 x,K*u x := expect_le_expect fun x _ ↦ mul_le_mul_of_nonneg_right (hb x) (hu x)
    _ = K * (𝔼 x,u x) := (mul_expect ..).symm
    _ ≤ K := mul_le_of_le_one_right hK hm

end Turn

end CoulombBEC
