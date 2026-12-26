module

public import CoulombBEC.CutChange
public import CoulombBEC.TransportVanish

/-!
# A moving smooth annulus and a transport correction for the exact point Hamiltonian
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ z : Amp b.N} {R ε : ℝ} {p : Wave}

def outerPotential (b : Box) (R ε : ℝ) : FieldFn b.N := fun X ↦
  (pairPotential b (greenKernel b.side R) X:ℂ) - tinyPotential b ε X

theorem outer_real (b : Box) (R ε : ℝ) (X : Torus b.N) :
    conj (outerPotential b R ε X) = outerPotential b R ε X := by
  simp only [outerPotential,tinyPotential,map_sub,Complex.conj_ofReal]

structure AnnularJet (b : Box) (R ε : ℝ) (p : Wave) (v : StrainJet b.side b.N)
    (T Q F D : VectorWave b.N) : Prop where
  shell : ∀ a, AxisJet b.side a (shellPotential b R ε) (T a)
  slope : ∀ a, AxisJet b.side a (planeScalar b.side p T) (Q a)
  force : ∀ a, AxisJet b.side a (outerPotential b R ε) (F a)
  corrected : ∀ a, AxisJet b.side a (v.correction F) (D a)

namespace WaveFrame

variable (A : WaveFrame b.side ψ) (B : WaveFrame b.side z)
    (v : StrainJet b.side b.N) (T Q F D : VectorWave b.N)

def remainderField (p : Wave) : VectorWave b.N :=
  (fun a ↦ rawField b.side p T Q a * A.val) - A.transportField v F D

def transportVector : VectorWave b.N := fun a ↦ v.val a * A.val

theorem transportVector_finite : FiniteField (A.transportVector v) :=
  vec_lp (fun a ↦ (v.first a a).val) A.base.lp

theorem remainder_finite (h : Ground b ψ) (hj : AnnularJet b R ε p v T Q F D) :
    FiniteField (A.remainderField v T Q F D p) :=
  (vec_lp (fun a ↦ ((planeVector_bdd b.side p (fun a ↦ (hj.shell a).coeff) a).smul (-4:ℂ)).add
    (hj.slope a).coeff) A.base.lp).sub (A.transport_finite v h
      (fun a ↦ (hj.force a).coeff) (fun a ↦ (hj.corrected a).coeff))

theorem full_equation (h : Eigen b (form b.side ψ) ψ) (hr : 0 < R) (hs : R < b.side/2) (ε : ℝ) :
    A.Solves (form b.side ψ) (outerPotential b R ε + tinyPotential b ε) := by
  filter_upwards [h.point_equation hr hs A.base A.laplace] with X hx
  simpa only [Pi.add_apply,outerPotential,sub_add_cancel] using hx

theorem corrected_identity (h : Ground b ψ) (hz : Eigen b (form b.side z) z)
    (hr : 0 < R) (hs : R < b.side/2) (he : 0 < ε) (he' : ε < b.side/2)
    (hj : AnnularJet b R ε p v T Q F D) :
    A.fluxFunctional B (A.remainderField v T Q F D p) +
      (gap b ψ z:ℂ)^2 * A.fluxFunctional B (A.transportVector v) =
      A.changeValue B p (shellPotential b R ε*B.val) (shellPotential b R ε*A.val) (gap b ψ z) +
      A.transportError B v (tinyPotential b ε*B.val) (tinyPotential b ε*A.val) (gap b ψ z) := by
  have hm := A.transport_identity B v h hz (A.full_equation h.eigen hr hs ε)
    (B.full_equation hz hr hs ε) hj.force (outer_real _ _ _) hj.corrected
      ((short_kernel he he').act h.eigen.regular A.base) ((short_kernel he he').act hz.regular B.base)
  have hf : FiniteField (fun a ↦ rawField b.side p T Q a * A.val) :=
    vec_lp (fun a ↦ ((planeVector_bdd b.side p (fun a ↦ (hj.shell a).coeff) a).smul (-4:ℂ)).add
      (hj.slope a).coeff) A.base.lp
  have ht := A.transport_finite v h (fun a ↦ (hj.force a).coeff) (fun a ↦ (hj.corrected a).coeff)
  unfold transportVector
  rw [remainderField,A.functional_sub B h hz.1 hf ht,
    A.smooth_flux B h hz p hj.shell (shell_real _ _ _) hj.slope,
    A.functional_coeff B h (fun a ↦ (v.first a a).val)]
  unfold displacementPair at hm
  linear_combination hm

end WaveFrame

end CoulombBEC
