module

public import CoulombBEC.ShellDerivative

/-!
# Rules for differentiating exact shell expressions at a single configuration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}
variable {a : Axis N} {U V : Torus N → ℝ} {u v : ℝ}

def SlopeAt (ℓ : ℝ) (X : Torus N) (a : Axis N) (U : Torus N → ℝ) (u : ℝ) :=
  HasDerivAt (fun t ↦ U (X + displacement ℓ t a)) u 0

namespace SlopeAt

theorem eq (h : SlopeAt ℓ X a U u) : axisD ℓ a U X = u := HasDerivAt.deriv h

theorem from_smooth (h : BoxSmooth ℓ U) (hl : 0 < ℓ) (he : axisD ℓ a U X = u) :
    SlopeAt ℓ X a U u := he ▸ h.slope hl a X

theorem add (h : SlopeAt ℓ X a U u) (g : SlopeAt ℓ X a V v) :
    SlopeAt ℓ X a (fun Y ↦ U Y + V Y) (u+v) := HasDerivAt.add h g

theorem sub (h : SlopeAt ℓ X a U u) (g : SlopeAt ℓ X a V v) :
    SlopeAt ℓ X a (fun Y ↦ U Y - V Y) (u-v) := HasDerivAt.sub h g

theorem mul (h : SlopeAt ℓ X a U u) (g : SlopeAt ℓ X a V v) :
    SlopeAt ℓ X a (fun Y ↦ U Y * V Y) (u * V X + U X * v) := by
  have he := HasDerivAt.mul h g
  simp only [disp_zero,add_zero] at he
  exact he

theorem scale (h : SlopeAt ℓ X a U u) (r : ℝ) :
    SlopeAt ℓ X a (fun Y ↦ r * U Y) (r*u) := HasDerivAt.const_mul r h

theorem pow (h : SlopeAt ℓ X a U u) (n : ℕ) :
    SlopeAt ℓ X a (fun Y ↦ U Y ^ n) (n * U X^(n-1) * u) := by
  have he := HasDerivAt.pow h n
  simp only [disp_zero,add_zero] at he
  exact he

end SlopeAt

namespace OpenShell
variable (h : OpenShell ℓ R ε i j X)
include h

theorem Y (a : Axis N) (c : Three) :
    SlopeAt ℓ X a (pairCoord ℓ i j c) (if c = a.2 then pairSign i j a.1 else 0) :=
  SlopeAt.from_smooth (pairCoord_smooth h.side _ _ _) h.side (h.d_coord a c)

theorem angle (a : Axis N) (p : Wave) :
    SlopeAt ℓ X a (pairArgument ℓ p i j) (pairSign i j a.1 * waveCoord ℓ p a.2) :=
  SlopeAt.from_smooth (pairArgument_smooth h.side _ _ _) h.side (h.d_argument a p)

theorem G (a : Axis N) :
    SlopeAt ℓ X a (bandGreen ℓ R ε i j)
      (-pairSign i j a.1 * pairCoord ℓ i j a.2 X * bandGreen ℓ R ε i j X ^ 3) :=
  SlopeAt.from_smooth (h.smooth _ _) h.side (h.d_green a)

end OpenShell

end CoulombBEC
