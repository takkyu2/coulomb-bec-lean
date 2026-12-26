module

public import CoulombBEC.PolarizedFlux

/-!
# Moving a smooth coefficient through the polarized quotient identity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {k : Axis N} {F G H P Q S Z Y U V : FieldFn N}

def conjugated (U : FieldFn N) : FieldFn N := fun x ↦ conj (U x)

theorem ratioProd_mul (F G Z U : FieldFn N) :
    ratioProd F G (U * Z) = U * ratioProd F G Z := by
  funext x
  change G x / F x * (U x * Z x) = U x * (G x / F x * Z x)
  rw [mul_left_comm]

theorem ratioProd_lp (hu : BoundedWave U) (h : MemLp (ratioProd F G Z) 2 volume) :
    MemLp (ratioProd F G (conjugated U * Z)) 2 volume := by
  rw [ratioProd_mul]
  exact hu.conjugated.lp h

theorem conjugated_move (U Z Y : FieldFn N) : wavePair (conjugated U * Z) Y = testPair U Z Y := by
  rw [wavePair,testPair_apply]
  simp only [Pi.mul_apply,conjugated,map_mul,Complex.conj_conj]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

theorem Transverse.weighted_pair (hg : Transverse F G) (hh : Transverse F H)
    (hf : Derivative (axisLine ℓ k) F P) (hq : Derivative (axisLine ℓ k) G Q)
    (hs : Derivative (axisLine ℓ k) H S) (hz : Derivative (axisLine ℓ k) Z Y)
    (hu : AxisJet ℓ k U V) (hp : ∀ᵐ x, conj (P x) = -P x)
    (hgg : MemLp (ratioProd F G G) 2 volume) (hhh : MemLp (ratioProd F H H) 2 volume)
    (hgh : MemLp (ratioProd F G H) 2 volume)
    (hgp : MemLp (ratioProd F G P) 2 volume) (hhp : MemLp (ratioProd F H P) 2 volume)
    (hgz : MemLp (ratioProd F G Z) 2 volume) (hhz : MemLp (ratioProd F H Z) 2 volume)
    (hpz : MemLp (ratioProd F P Z) 2 volume) :
    testPair U (relativeGrad F Z P Y) (ratioProd F G H) -
      testPair V Z (ratioProd F G H) =
      -(testPair U (ratioProd F G Z) S + testPair U (ratioProd F H Z) Q) := by
  have hm : Derivative (axisLine ℓ k) (conjugated U * Z) (conjugated U * Y - conjugated V * Z) := by
    have he := hu.adjoint.product hz
    simp only [neg_mul,← sub_eq_add_neg] at he
    exact he
  have he := hg.polarized hh hf hq hs hm hp hgg hhh hgh hgp hhp
    (ratioProd_lp hu.val hgz) (ratioProd_lp hu.val hhz) (ratioProd_lp hu.val hpz)
  have hx : relativeGrad F (conjugated U * Z) P (conjugated U * Y - conjugated V * Z) =
      (fun x ↦ (conjugated U * relativeGrad F Z P Y) x - (conjugated V * Z) x) := by
    funext x
    simp only [relativeGrad,Pi.sub_apply,Pi.mul_apply]
    ring
  have hr : MemLp (relativeGrad F Z P Y) 2 volume := hz.2.lim.sub hpz
  have h₁ : MemLp (conjugated U * relativeGrad F Z P Y) 2 volume := hu.val.conjugated.lp hr
  have h₂ : MemLp (conjugated V * Z) 2 volume := hu.coeff.conjugated.lp hz.1
  rw [hx,wavePair_left_sub h₁ h₂ hgh,ratioProd_mul,ratioProd_mul] at he
  simpa only [conjugated_move] using he

end CoulombBEC
