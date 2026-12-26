module

public import CoulombBEC.LocalDerivative

/-!
# Exact divergence of the frozen balanced displacement
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

theorem sum_sign_sq (hne : i ≠ j) (F : Three → ℝ) :
    (∑ a : Axis N, pairSign i j a.1 ^ 2 * F a.2) = 2 * ∑ c, F c := by
  have hh (k) : pairSign i j k ^ 2 =
      (if k=i then 1 else 0) + (if k=j then 1 else 0) := by
    unfold pairSign
    by_cases hi : k = i
    · simp [hi,hne]
    by_cases hj : k = j
    · simp [hj,hne.symm]
    simp [hi,hj]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,hh,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  norm_num

def driftDiv (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (X : Torus N) :=
  ∑ a : Axis N, pairSign i j a.1 * axisD ℓ a (driftProfile ℓ R ε p i j a.2) X

def angularGreen (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (X : Torus N) :=
  pairArgument ℓ p i j X^2 * bandGreen ℓ R ε i j X

namespace OpenShell
variable (h : OpenShell ℓ R ε i j X)
include h

theorem drift_derivative (p : Wave) (a : Axis N) :
    let u := pairArgument ℓ p i j X
    let g := bandGreen ℓ R ε i j X
    let y := pairCoord ℓ i j a.2 X
    axisD ℓ a (driftProfile ℓ R ε p i j a.2) X = pairSign i j a.1 *
      (u^2*g + waveCoord ℓ p a.2*y*(2*u*g) - y^2*(u^2*g^3)) := by
  have hd := (((h.Y a a.2).mul ((h.angle a p).mul (h.angle a p))).mul (h.G a)).eq
  rw [ite_eq_left rfl] at hd
  exact hd.trans (by ring)

theorem divergence (p : Wave) : driftDiv ℓ R ε p i j X = 8 * angularGreen ℓ R ε p i j X := by
  let u := pairArgument ℓ p i j X
  let g := bandGreen ℓ R ε i j X
  let y (c : Three) := pairCoord ℓ i j c X
  let f (c : Three) := u^2*g + waveCoord ℓ p c * y c * (2*u*g) - y c^2*(u^2*g^3)
  have he (a : Axis N) : pairSign i j a.1 * axisD ℓ a (driftProfile ℓ R ε p i j a.2) X =
      pairSign i j a.1 ^ 2 * f a.2 := by
    rw [h.drift_derivative p a,← mul_assoc,← sq]
  rw [driftDiv,sum_congr rfl (fun a _ ↦ he a),sum_sign_sq h.ne]
  unfold f
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have ht : ∑ c, waveCoord ℓ p c * y c = u := pairing p
  have hn : (∑ c, y c ^ 2) * g^2 = 1 := h.normalize
  rw [ht]
  change _ = 8*(u^2*g)
  push_cast
  linear_combination -2*u^2*g*hn

end OpenShell

end CoulombBEC
