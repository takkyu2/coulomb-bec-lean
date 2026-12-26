module

public import CoulombBEC.DriftDivergence

/-!
# The two-endpoint Laplacian of the angular factor
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def realTrace (ℓ : ℝ) (F : Torus N → ℝ) := ∑ a, axisD ℓ a (axisD ℓ a F)

def flowScalar (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (X : Torus N) :=
  2 * pairArgument ℓ p i j X ^ 2 * bandGreen ℓ R ε i j X ^ 3 -
    energy ℓ p * bandGreen ℓ R ε i j X

def flowLead (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a : Three) (X : Torus N) :=
  let u := pairArgument ℓ p i j X
  let y := pairCoord ℓ i j a X
  let g := bandGreen ℓ R ε i j X
  6*u^2*y*g^5 - (4*u*waveCoord ℓ p a + energy ℓ p*y)*g^3

namespace OpenShell

variable (h : OpenShell ℓ R ε i j X)
include h

theorem angular_d (p : Wave) (a : Axis N) :
    axisD ℓ a (angularGreen ℓ R ε p i j) X =
      pairSign i j a.1 * (2 * waveCoord ℓ p a.2 * (pairArgument ℓ p i j X * bandGreen ℓ R ε i j X) -
      pairArgument ℓ p i j X^2 * pairCoord ℓ i j a.2 X * bandGreen ℓ R ε i j X^3) := by
  exact (((h.angle a p).pow 2).mul (h.G a)).eq.trans (by norm_num; ring)

theorem angular_dd (p : Wave) (a : Axis N) :
    let u := pairArgument ℓ p i j X
    let g := bandGreen ℓ R ε i j X
    let y := pairCoord ℓ i j a.2 X
    let k := waveCoord ℓ p a.2
    axisD ℓ a (axisD ℓ a (angularGreen ℓ R ε p i j)) X =
      pairSign i j a.1 ^ 2 * (k^2*(2*g) - k*y*(4*u*g^3) - u^2*g^3 + y^2*(3*u^2*g^5)) := by
  have hh := axisD_congr (h.around.mono fun _ hy ↦ hy.angular_d p a) ℓ a
  have hu := h.angle a p
  have hg := h.G a
  have hd := ((((hu.mul hg).scale (2*waveCoord ℓ p a.2)).sub
    ((((hu.pow 2).mul (h.Y a a.2))).mul (hg.pow 3))).scale (pairSign i j a.1)).eq
  rw [ite_eq_left rfl] at hd
  exact hh.eq_of_nhds.trans (hd.trans (by norm_num; ring))

theorem trace_angle (p : Wave) :
    realTrace ℓ (angularGreen ℓ R ε p i j) X = -4 * flowScalar ℓ R ε p i j X := by
  let u := pairArgument ℓ p i j X
  let g := bandGreen ℓ R ε i j X
  let y (c : Three) := pairCoord ℓ i j c X
  let k := waveCoord ℓ p
  let f (c : Three) := k c^2*(2*g) - k c*y c*(4*u*g^3) - u^2*g^3 + y c^2*(3*u^2*g^5)
  rw [realTrace,Finset.sum_apply,sum_congr rfl (fun a _ ↦ h.angular_dd p a),sum_sign_sq h.ne f]
  unfold f
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have ht : ∑ c, k c * y c = u := pairing p
  have hn : (∑ c, y c ^ 2) * g^2 = 1 := h.normalize
  have hk : ∑ c, k c^2 = energy ℓ p := waveCoord_sq _ _
  rw [ht,hk]
  change _ = -4*(2*u^2*g^3-energy ℓ p*g)
  push_cast
  linear_combination 6*u^2*g^3*hn

theorem scalar_slope (p : Wave) (a : Axis N) : axisD ℓ a (flowScalar ℓ R ε p i j) X =
    -pairSign i j a.1 * flowLead ℓ R ε p i j a.2 X := by
  have hd := ((((h.angle a p).pow 2).scale 2).mul ((h.G a).pow 3)).sub
    ((h.G a).scale (energy ℓ p))
  exact hd.eq.trans (by unfold flowLead; norm_num; ring)

end OpenShell

end CoulombBEC
