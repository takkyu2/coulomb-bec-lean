module

public import CoulombBEC.ChartAlgebra

/-!
# Strict comparison on a finite conducting network with absorption
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {J : Type} [Fintype J] {P : J → J → ℝ} {u f v g : J → ℝ}

def networkL (P : J → J → ℝ) (v : J → ℝ) (y : J) :=
  ∑ z, P y z * (v y - v z)

def absorber (P : J → J → ℝ) (u v : J → ℝ) (y : J) :=
  networkL P v y + u y * v y

structure Conducting (P : J → J → ℝ) (u : J → ℝ) : Prop where
  link : ∀ y z, 0 < P y z
  nonneg : ∀ y, 0 ≤ u y
  sink : ∃ y, 0 < u y

theorem absorber_sub (P : J → J → ℝ) (u f g : J → ℝ) :
    absorber P u (f - g) = absorber P u f - absorber P u g := by
  funext y
  simp only [absorber,networkL,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

theorem absorber_complement (P : J → J → ℝ) (u f : J → ℝ) :
    absorber P u (1 - f) = u - absorber P u f := by
  rw [absorber_sub]
  have he : absorber P u 1 = u := by
    funext i
    simp [absorber,networkL]
  rw [he]

namespace Conducting
variable (h : Conducting P u)
include h

theorem min_rigid (hf : ∀ y, 0 ≤ absorber P u f y) {y : J}
    (hm : ∀ z, f y ≤ f z) (hy : f y ≤ 0) : f = 0 := by
  have hl (z) : P y z * (f y - f z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (h.link y z).le (sub_nonpos.mpr (hm z))
  have he (z) : f z = f y := by
    refine le_antisymm (le_of_not_gt fun ht ↦ ?_) (hm z)
    have hs : networkL P f y < 0 := sum_neg' (fun i _ ↦ hl i)
      ⟨z,mem_univ _,mul_neg_of_pos_of_neg (h.link y z) (sub_neg.mpr ht)⟩
    exact (not_lt_of_ge (hf y))
      (add_neg_of_neg_of_nonpos hs (mul_nonpos_of_nonneg_of_nonpos (h.nonneg y) hy))
  obtain ⟨i,hi⟩ := h.sink
  have hh := hf i
  simp only [absorber,networkL,he,sub_self,mul_zero,sum_const_zero,zero_add] at hh
  funext z
  exact (he z).trans (le_antisymm hy (nonneg_of_mul_nonneg_right hh hi))

theorem nonneg_of_image (hf : ∀ y, 0 ≤ absorber P u f y) (y : J) : 0 ≤ f y := by
  obtain ⟨i,-,hi⟩ := exists_min_image univ f ⟨y,mem_univ _⟩
  by_contra! hn
  have he := h.min_rigid hf (fun z ↦ hi z (mem_univ z)) ((hi _ (mem_univ y)).trans hn.le)
  simp [he] at hn

theorem positive_of_image (hf : ∀ y, 0 ≤ absorber P u f y)
    (hp : ∃ y, 0 < absorber P u f y) (y : J) : 0 < f y := by
  by_contra! hn
  have he := h.min_rigid hf (fun z ↦ hn.trans (h.nonneg_of_image hf z)) hn
  obtain ⟨i,hi⟩ := hp
  simp [he,absorber,networkL] at hi

theorem injective : Function.Injective (absorber P u) := by
  intro f g he
  have ha : ∀ y, 0 ≤ absorber P u (f-g) y := by simp [absorber_sub,he]
  have hb : ∀ y, 0 ≤ absorber P u (g-f) y := by simp [absorber_sub,he]
  exact funext fun y ↦ le_antisymm (sub_nonneg.mp (h.nonneg_of_image hb y))
    (sub_nonneg.mp (h.nonneg_of_image ha y))

end Conducting

end CoulombBEC
