module

public import CoulombBEC.ShortSourceRow
public import CoulombBEC.RemovedCore

/-!
# The two differentiated potential terms in the transport identity
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {F G : VectorWave b.N}

def ForceSmooth (ℓ : ℝ) {N : ℕ} (F : VectorWave N) :=
  ∀ a c, AxisJet ℓ a (F c) (pD ℓ a (F c))

theorem ForceSmooth.add (hf : ForceSmooth b.side F) (hg : ForceSmooth b.side G) :
    ForceSmooth b.side (F+G) := by
  intro a c
  have hh := (hf a c).add (hg a c)
  rw [Pi.add_apply,hh.pD_eq]
  exact hh

theorem CutBand.force_smooth (h : CutBand b.side R ε) : ForceSmooth b.side (shortForce b R ε) :=
  fun a c ↦ (h.short_smooth c).jet b.side_pos a

def farPotential (b : Box) (R : ℝ) : FieldFn b.N :=
  fun X ↦ (pairPotential b (longKernel b.side R) X:ℂ)

theorem outer_split (b : Box) (R ε : ℝ) :
    outerPotential b R ε = shellPotential b R ε + farPotential b R := by
  funext X
  simp only [outerPotential,shellPotential,tinyPotential,farPotential,Pi.add_apply,
    pairPotential,greenKernel,sum_add_distrib,mul_add,Complex.ofReal_add]
  ring

structure ForceLaw (b : Box) (R : ℝ) (G : VectorWave b.N) : Prop where
  valid : ∀ a, AxisJet b.side a (farPotential b R) (G a)
  smooth : ForceSmooth b.side G

namespace StrainJet
variable {N : ℕ} {ℓ : ℝ} (v : StrainJet ℓ N) {F G : VectorWave N}

def direct (F : VectorWave N) (a : Axis N) := ∑ c, v.d a c * F c

def transposeAction (F : VectorWave N) (a : Axis N) := ∑ c, v.d c a * F c

def curvature (F : VectorWave N) (a : Axis N) := ∑ c, v.val c * pD ℓ a (F c)

def mechanical (F : VectorWave N) : VectorWave N :=
  v.direct F + (2:ℂ) • v.transposeAction F + v.curvature F

theorem drag_jet (hf : ForceSmooth ℓ F) (a : Axis N) :
    AxisJet ℓ a (v.drag F) (v.transposeAction F a + v.curvature F a) := by
  rw [drag,transposeAction,curvature,← sum_add_distrib]
  exact AxisJet.sum fun c _ ↦ (v.first c a).mul (hf a c)

theorem mechanical_add (hf : ForceSmooth ℓ F) (hg : ForceSmooth ℓ G) :
    v.mechanical (F+G) = v.mechanical F + v.mechanical G := by
  funext a
  have he (c) := ((hf a c).add (hg a c)).pD_eq
  simp only [mechanical,Pi.add_apply,Pi.smul_apply,direct,transposeAction,curvature,
    he,mul_add,sum_add_distrib,smul_add]
  abel

theorem mechanical_identity (hf : ForceSmooth ℓ F) (a : Axis N) :
    v.mechanical F a = v.twist F a + pD ℓ a (v.drag F) := by
  rw [(v.drag_jet hf a).pD_eq]
  funext X
  simp only [mechanical,Pi.add_apply,Pi.smul_apply,smul_eq_mul,twist,direct,transposeAction,
    sum_add_distrib]
  ring

theorem scalar_smooth (hv : ∀ a, BoxSmooth ℓ (v.val a)) : BoxSmooth ℓ v.scalar := by
  refine BoxSmooth.sum fun a _ ↦ BoxSmooth.sum fun k _ ↦ ?_
  rw [v.third_eq]
  exact (((hv a).p a).p k).p k

theorem correction_jet (hl : 0 < ℓ) (hv : ∀ a, BoxSmooth ℓ (v.val a))
    (hf : ForceSmooth ℓ F) (a : Axis N) :
    AxisJet ℓ a (v.correction F) (pD ℓ a v.scalar + (-2:ℂ) • pD ℓ a (v.drag F)) := by
  rw [(v.drag_jet hf a).pD_eq]
  exact ((v.scalar_smooth hv).jet hl a).add ((v.drag_jet hf a).smul _)

end StrainJet

end CoulombBEC
