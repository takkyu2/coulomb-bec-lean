module

public import CoulombBEC.OpenShell

/-!
# The first coordinate, angle, and Green derivatives throughout the shell
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

namespace OpenShell

variable (h : OpenShell ℓ R ε i j X)
include h

theorem d_coord (a : Axis N) (c : Three) :
    axisD ℓ a (pairCoord ℓ i j c) X = if c = a.2 then pairSign i j a.1 else 0 := by
  let u := if c = a.2 then pairSign i j a.1 else 0
  have hd : HasDerivAt (fun t : ℝ ↦ liftPair ℓ i j X c + t*u) u 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add (liftPair ℓ i j X c)
  rw [axisD]
  refine (hd.congr_of_eventuallyEq ?_).deriv
  filter_upwards [h.y_orbit a] with t ht
  rw [ht.1.coord,ht.2]
  by_cases hc : c = a.2
  · simp [hc,axisUnit,u]
  simp [axisUnit,u,hc]

theorem d_argument (a : Axis N) (p : Wave) :
    axisD ℓ a (pairArgument ℓ p i j) X = pairSign i j a.1 * waveCoord ℓ p a.2 := by
  rw [pairArgument,BoxSmooth.d_sum (fun k _ ↦
    (pairCoord_smooth h.side i j k).scale (waveCoord ℓ p k)) h.side a,Finset.sum_apply]
  simp only [fun k ↦ (pairCoord_smooth h.side i j k).d_scale h.side a (waveCoord ℓ p k),
    Pi.smul_apply,smul_eq_mul,h.d_coord,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_comm]

theorem d_radius (a : Axis N) :
    HasDerivAt (fun t ↦ sep ℓ i j (X + displacement ℓ t a))
      (pairSign i j a.1 * pairCoord ℓ i j a.2 X / sep ℓ i j X) 0 := by
  have hn : ‖liftPair ℓ i j X‖ = sep ℓ i j X := lift_norm h.side _
  have hx : liftPair ℓ i j X ≠ 0 := norm_pos_iff.mp (hn.symm ▸ h.nonzero)
  let v := pairSign i j a.1
  have hv : HasDerivAt (fun t : ℝ ↦ t*v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).mul_const v
  have he := (axis_norm a.2 hx).comp_of_eq 0 hv (zero_mul _).symm
  rw [h.coord,← hn,mul_div_assoc,mul_comm]
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [h.y_orbit a] with t ht
  dsimp only [Function.comp_apply,v]
  rw [← ht.2]
  exact (lift_norm h.side _).symm

theorem d_green (a : Axis N) : axisD ℓ a (bandGreen ℓ R ε i j) X =
    -pairSign i j a.1 * pairCoord ℓ i j a.2 X * bandGreen ℓ R ε i j X ^ 3 := by
  have hh := h.nonzero
  have he := (h.d_radius a).inv (by simpa [disp_zero] using hh.ne')
  simp only [disp_zero,add_zero] at he
  rw [axisD,h.green]
  refine (HasDerivAt.deriv (he.congr_of_eventuallyEq ?_)).trans ?_
  · filter_upwards [h.y_orbit a] with t ht
    exact ht.1.green
  field_simp

end OpenShell

end CoulombBEC
