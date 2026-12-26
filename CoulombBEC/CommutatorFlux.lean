module

public import CoulombBEC.MovingBlock

/-!
# Fourier matrix element of the free part of the stress commutator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {ψ z : Amp N} {p : Wave} {j : Fin N}
    {A B P R Q : FieldFn N}

def stressSource (ℓ : ℝ) (j : Fin N) (p : Wave) (ψ : Amp N) :=
  (2:ℝ) • longitudinal ℓ j p (longitudinal ℓ j p ψ) +
    energy ℓ p • longitudinal ℓ j p ψ

def kineticBracket (ℓ : ℝ) (p : Wave) (ψ z : Amp N) :=
  ∑ j, dot (move (kick j p) (longitudinal ℓ j p z)) (stressSource ℓ j p ψ)

theorem RealWave.source (hp : RealWave P (longitudinal ℓ j p ψ))
    (hq : RealWave Q (longitudinal ℓ j p (longitudinal ℓ j p ψ))) :
    RealWave (fun X ↦ 2*Q X + (energy ℓ p:ℂ)*P X) (stressSource ℓ j p ψ) := by
  simpa only [Complex.ofReal_ofNat,stressSource] using (hq.scale 2).add (hp.scale (energy ℓ p))

theorem kineticBracket_term (ha : RealWave A ψ) (hb : RealWave B z)
    (hp : RealWave P (longitudinal ℓ j p ψ))
    (hq : RealWave Q (longitudinal ℓ j p (longitudinal ℓ j p ψ)))
    (hr : RealWave R (longitudinal ℓ j p z)) (ht : Transverse A P)
    (hpp : MemLp (fun X ↦ P X / A X * P X) 2 volume)
    (hpz : MemLp (fun X ↦ P X / A X * (character (-kick j p) X * B X)) 2 volume) :
    (dot (move (kick j p) (longitudinal ℓ j p z)) (stressSource ℓ j p ψ) : ℂ) =
      wavePair (fun X ↦ character (-kick j p) X * relativeGrad A B P R X)
        (kineticFlux (energy ℓ p) A P Q) := by
  have hf : Derivative (parallelLine ℓ j p) A P := ha.derivative hp
  have hg : Derivative (parallelLine ℓ j p) P Q := hp.derivative hq
  have hz := (hb.move (kick j p)).derivative (L := parallelLine ℓ j p) (hb.long_change hr)
  have he := ht.flux hf hg hz hpp hpz (energy ℓ p)
  simp only [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg,sub_add_cancel] at he
  rw [← (hr.move (kick j p)).integral_dot (hp.source hq)]
  refine he.trans ?_
  congr 1
  funext X
  unfold relativeGrad
  ring

end CoulombBEC
