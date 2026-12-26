module

public import CoulombBEC.Network

/-!
# Symmetric summation and the two weighted Dirichlet inequalities
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {J : Type} [Fintype J] {P : J → J → ℝ} {u f v g : J → ℝ}

theorem network_exchange (hp : ∀ y z, P y z = P z y) (f g : J → ℝ) :
    ∑ y, f y * networkL P g y = ∑ y, g y * networkL P f y := by
  simp only [networkL,mul_sum,mul_sub,sum_sub_distrib]
  have he : ∑ y, ∑ z, f y * (P y z * g z) = ∑ y, ∑ z, g y * (P y z * f z) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    rw [hp z y]
    ring
  rw [he]
  congr 1
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  ring

theorem network_conserves (hp : ∀ y z, P y z = P z y) (f : J → ℝ) :
    ∑ y, networkL P f y = 0 := by
  simpa [networkL] using network_exchange hp (fun _ ↦ 1) f

theorem network_energy (hp : ∀ y z, P y z = P z y) (hn : ∀ y z, 0 ≤ P y z)
    (hg : ∀ y, 0 < g y) (v u : J → ℝ) :
    ∑ y, (u y * g y + absorber P u g y) * (v y / g y)^2 ≤
      2 * ∑ y, absorber P u v y * (v y / g y) := by
  let w := fun y ↦ v y / g y
  have hw (y) : g y * w y = v y := mul_div_cancel₀ _ (hg y).ne'
  have hz : ∑ y, networkL P (fun z ↦ g z * w z ^ 2) y = 0 := network_conserves hp _
  rw [← sub_zero (2 * _),← hz,mul_sum,← sum_sub_distrib]
  change ∑ y, (u y * g y + absorber P u g y) * (w y)^2 ≤ _
  refine sum_le_sum fun y _ ↦ ?_
  have hi : 0 ≤ ∑ z, P y z * g z * (w y - w z)^2 :=
    sum_nonneg fun z _ ↦ mul_nonneg (mul_nonneg (hn y z) (hg z).le) (sq_nonneg _)
  have he : 2 * (absorber P u v y * w y) -
      networkL P (fun z ↦ g z * w z ^ 2) y -
      (u y * g y + absorber P u g y) * w y ^ 2 =
      ∑ z, P y z * g z * (w y - w z)^2 := by
    calc
      _ = 2 * (networkL P v y * w y) - networkL P (fun z ↦ g z * w z ^ 2) y -
          networkL P g y * w y ^ 2 := by
        unfold absorber
        rw [← hw y]
        ring
      _ = _ := by
        simp only [networkL,sum_mul,mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [← hw y,← hw z]
        ring
  exact sub_nonneg.mp (hi.trans he.ge)

end CoulombBEC
