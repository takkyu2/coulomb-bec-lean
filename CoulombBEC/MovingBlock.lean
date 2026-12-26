module

public import CoulombBEC.FluxNorm

/-!
# Phase change of a first-order test in the commutator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f : Amp N} {U V : FieldFn N} {p : Wave} {i : Fin N}

theorem long_shift (ℓ : ℝ) (j : Fin N) (p : Wave) (z : Amp N) :
    longitudinal ℓ j p (move (kick j p) z) =
      move (kick j p) (longitudinal ℓ j p z) + (-energy ℓ p) • move (kick j p) z := by
  funext x
  simp only [longitudinal_eq,move,Pi.add_apply,Pi.smul_apply,smul_eq_mul,kick_same,
    twiceDot_add,twiceDot_self]
  ring

theorem RealWave.long_change (h : RealWave U f) (hv : RealWave V (longitudinal ℓ i p f)) :
    RealWave (fun X ↦ character (-kick i p) X * V X +
      ((-energy ℓ p:ℝ):ℂ) * (character (-kick i p) X * U X))
      (longitudinal ℓ i p (CoulombBEC.move (kick i p) f)) := by
  rw [long_shift]
  exact (hv.move _).add ((h.move _).scale _)

variable {b : Box} {ψ z : Amp b.N} {A B : FieldFn b.N} {M Y : Axis b.N → FieldFn b.N}
    {P R Q : FieldFn b.N} {j : Fin b.N}

theorem Ground.transverse (h : Ground b ψ) (ha : RealWave A ψ)
    (hp : RealWave P (longitudinal b.side j p ψ)) :
    Transverse A P := by
  refine ⟨ha.lp,hp.lp,h.nonvanishing ha,h.real_position ha,?_⟩
  have hh := hp.scale (-1)
  have he : reflect (longitudinal b.side j p ψ) = (-1:ℝ) • longitudinal b.side j p ψ := by
    funext x
    have hx : ψ (-x) = ψ x := congrFun h.even x
    simp [reflect,longitudinal_eq,hx,neg_div]
  have hu : fc (fun X ↦ conj (P X)) = fc (fun X ↦ ((-1:ℝ):ℂ)*P X) := by
    funext x
    rw [hp.conjugate.formula,he,hh.formula]
  filter_upwards [fc_unique hp.conjugate.lp hh.lp hu] with X hx
  simpa using hx

theorem Ground.shifted_ratio (h : Ground b ψ) (hz : Domain b.side z)
    (ha : RealWave A ψ) (hb : RealWave B z)
    (hm : ∀ i, RealWave (M i) (momentum b.side i ψ))
    (hy : ∀ i, RealWave (Y i) (momentum b.side i z)) (p : Wave) (j : Fin b.N) :
    MemLp (fun X ↦ blockDir b.side p M j X / A X *
      (character (-kick j p) X * B X)) 2 volume := by
  have hl := (h.parallel_relative hz ha hb hm hy p).1 j
  have hi := (blockDir_real hy p j).lp.sub hl
  convert character_mul hi (-kick j p) using 1
  funext X
  simp only [Pi.sub_apply,relativeGrad]
  ring

end CoulombBEC
