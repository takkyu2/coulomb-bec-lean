module

public import CoulombBEC.Longitudinal

/-!
# Flux form of the commutator of the kinetic energy and longitudinal stress
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F P Q Z Y : FieldFn N}

def kineticFlux (t : ℝ) (F P Q : FieldFn N) : FieldFn N :=
  fun X ↦ 2 * Q X + (t:ℂ)*P X - P X / F X * P X

theorem kineticFlux_lp (t : ℝ) (hp : MemLp P 2 volume) (hq : MemLp Q 2 volume)
    (hpp : MemLp (fun X ↦ P X / F X * P X) 2 volume) :
    MemLp (kineticFlux t F P Q) 2 volume :=
  ((hq.const_mul _).add (hp.const_mul _)).sub hpp

theorem Transverse.flux (h : Transverse F P)
    (hf : Derivative L F P) (hg : Derivative L P Q) (hz : Derivative L Z Y)
    (hpp : MemLp (fun X ↦ P X / F X * P X) 2 volume)
    (hpz : MemLp (fun X ↦ P X / F X * Z X) 2 volume) (t : ℝ) :
    wavePair (fun X ↦ Y X + (t:ℂ)*Z X) (fun X ↦ 2 * Q X + (t:ℂ)*P X) =
      wavePair (fun X ↦ relativeGrad F Z P Y X + (t:ℂ)*Z X) (kineticFlux t F P Q) := by
  let R := fun X ↦ P X / F X * Z X
  let V := fun X ↦ Y X + (t:ℂ)*Z X
  let S := fun X ↦ 2 * Q X + (t:ℂ)*P X
  let B := fun X ↦ P X / F X * P X
  have hv : MemLp V 2 volume := hz.2.lim.add (hz.1.const_mul _)
  have hs : MemLp S 2 volume := (hg.2.lim.const_mul _).add (hg.1.const_mul _)
  have hw : MemLp (relativeGrad F Z P Y) 2 volume := hz.2.lim.sub hpz
  have hi : Integrable (fun X ↦ conj (V X) * S X) volume := (conjugate_lp hv).integrable_mul hs
  have hj : Integrable (fun X ↦ conj (relativeGrad F Z P Y X) * B X) volume :=
    (conjugate_lp hw).integrable_mul hpp
  have hk : Integrable (fun X ↦ conj (R X) * Q X) volume :=
    (conjugate_lp hpz).integrable_mul hg.2.lim
  have hu : wavePair (relativeGrad F Z P Y) B = -2 * wavePair R Q :=
    h.relative_ibp hf hg hz hpp hpp hpz hpz h.im
  change wavePair V S = _
  rw [show wavePair V S = wavePair V S - wavePair (relativeGrad F Z P Y) B +
    (-2)*wavePair R Q by rw [hu]; ring]
  unfold wavePair
  rw [← integral_const_mul,← integral_sub hi hj]
  erw [← integral_add (hi.sub hj) (hk.const_mul (-2))]
  refine integral_congr_ae ?_
  filter_upwards [h.im,h.re] with X hx hy
  simp only [kineticFlux,B,R,V,S,relativeGrad,Pi.sub_apply,map_add,map_sub,map_mul,map_div₀,
    hx,hy,Complex.conj_ofReal]
  ring

end CoulombBEC
