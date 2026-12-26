module

public import CoulombBEC.SmoothSums

/-!
# A scalar calculus for one configuration derivative at a time
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {a : Axis N} {X : Torus N}
    {U V : Torus N → ℝ} {u v : ℝ}

def Varies (ℓ : ℝ) (a : Axis N) (X : Torus N) (U : Torus N → ℝ) (u : ℝ) :=
  HasDerivAt (fun t ↦ U (X+displacement ℓ t a)) u 0

theorem BoxSmooth.varies (h : BoxSmooth ℓ U) (hl : 0 < ℓ) (a : Axis N) (X : Torus N) :
    Varies ℓ a X U (axisD ℓ a U X) := h.slope hl a X

namespace Varies

theorem value (h : Varies ℓ a X U u) : axisD ℓ a U X = u :=
  HasDerivAt.deriv h

theorem fixed (r : ℝ) : Varies ℓ a X (fun _ ↦ r) 0 := hasDerivAt_const _ _

theorem plus (h : Varies ℓ a X U u) (k : Varies ℓ a X V v) :
    Varies ℓ a X (fun Y ↦ U Y + V Y) (u + v) := HasDerivAt.add h k

theorem minus (h : Varies ℓ a X U u) (k : Varies ℓ a X V v) :
    Varies ℓ a X (fun Y ↦ U Y - V Y) (u - v) := HasDerivAt.sub h k

theorem times (h : Varies ℓ a X U u) (k : Varies ℓ a X V v) :
    Varies ℓ a X (fun Y ↦ U Y * V Y) (u * V X + U X * v) := by
  have hd := HasDerivAt.mul h k
  simp only [disp_zero,add_zero] at hd
  exact hd

theorem squares (h : Varies ℓ a X U u) :
    Varies ℓ a X (fun Y ↦ U Y^2) (2 * U X * u) := by
  rw [show 2 * U X * u = u * U X + U X * u by ring]
  simp only [pow_two]
  exact h.times h

theorem root (h : Varies ℓ a X U u) (hp : 0 < U X) :
    Varies ℓ a X (fun Y ↦ Real.sqrt (U Y)) (u / (2 * Real.sqrt (U X))) := by
  have hd := HasDerivAt.sqrt h (by simp only [disp_zero,add_zero]; exact hp.ne')
  simp only [disp_zero,add_zero] at hd
  exact hd

theorem recip (h : Varies ℓ a X U u) (hp : 0 < U X) :
    Varies ℓ a X (fun Y ↦ (U Y)⁻¹) (-u / U X^2) := by
  have hd := HasDerivAt.inv h (by simp only [disp_zero,add_zero]; exact hp.ne')
  simp only [disp_zero,add_zero] at hd
  exact hd

theorem total {ι : Type*} [Fintype ι] {F : ι → Torus N → ℝ} {b : ι → ℝ}
    (h : ∀ i, Varies ℓ a X (F i) (b i)) :
    Varies ℓ a X (fun Y ↦ ∑ i, F i Y) (∑ i, b i) :=
  HasDerivAt.fun_sum (fun i _ ↦ h i)

theorem equal (h : Varies ℓ a X U u) (he : U = V) (k : Varies ℓ a X V v) : u = v :=
  h.value.symm.trans (he ▸ k.value : axisD ℓ a U X = v)

end Varies

end CoulombBEC
