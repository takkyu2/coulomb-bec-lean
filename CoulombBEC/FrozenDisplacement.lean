module

public import CoulombBEC.Compression
public import CoulombBEC.AngularTrace

/-!
# Freezing the phase at a configuration and tracing the exact shell divergence
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def frozenFlow (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (z : ℂ) :=
  opposite i j (fun a ↦ z • complexifyField (driftProfile ℓ R ε p i j a))

namespace CutBand
variable (h : CutBand ℓ R ε)
include h

theorem frozen_smooth (p : Wave) (i j : Fin N) (z : ℂ) (a : Axis N) :
    BoxSmooth ℓ (frozenFlow ℓ R ε p i j z a) :=
  ((h.drift_smooth p i j a.2).cplx.scale z).scale _

theorem angular_smooth (p : Wave) (i j : Fin N) :
    BoxSmooth ℓ (angularGreen ℓ R ε p i j) := by
  have hu := pairArgument_smooth h.side p i j
  unfold angularGreen
  simp only [sq]
  exact (hu.mul hu).mul (h.smooth _ _)

theorem scalar_smooth (p : Wave) (i j : Fin N) : BoxSmooth ℓ (flowScalar ℓ R ε p i j) := by
  have hu := pairArgument_smooth h.side p i j
  have hg := h.smooth i j
  unfold flowScalar
  simp only [sq,show ∀ z : ℝ, z^3 = z*z*z from fun _ ↦ by ring]
  exact (((hu.mul hu).scale 2).mul ((hg.mul hg).mul hg)).sub (hg.scale _)

theorem frozen_div (p : Wave) (i j : Fin N) (z : ℂ) (X : Torus N) :
    divP ℓ (frozenFlow ℓ R ε p i j z) X = (-Complex.I*z)*(driftDiv ℓ R ε p i j X:ℂ) := by
  rw [divP,Finset.sum_apply,driftDiv,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  have hd := h.drift_smooth p i j a.2
  rw [frozenFlow,opposite,(hd.cplx.scale z).p_scale h.side,hd.cplx.p_scale h.side,hd.p_real h.side]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,complexifyField]
  ring

end CutBand

theorem traceP_local {U V : FieldFn N} (he : U =ᶠ[𝓝 X] V) (ℓ : ℝ) :
    traceP ℓ U =ᶠ[𝓝 X] traceP ℓ V :=
  sum_locally fun k _ ↦ pD_congr (pD_congr he ℓ k) ℓ k

theorem traceP_smul_real {F : Torus N → ℝ} (hf : BoxSmooth ℓ F) (hl : 0 < ℓ) (z : ℂ)
    (X : Torus N) :
    traceP ℓ (z • complexifyField F) X = -z * (realTrace ℓ F X : ℂ) := by
  rw [traceP,Finset.sum_apply,realTrace,Finset.sum_apply,Complex.ofReal_sum,mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hf.cplx.p_scale hl,(hf.cplx.p k).p_scale hl,hf.pp_real hl]
  simp [complexifyField]

namespace OpenShell
variable (h : OpenShell ℓ R ε i j X)
include h

theorem frozen_trace (p : Wave) (z : ℂ) :
    traceP ℓ (divP ℓ (frozenFlow ℓ R ε p i j z)) X =
      -32*Complex.I*z*(flowScalar ℓ R ε p i j X:ℂ) := by
  have he : divP ℓ (frozenFlow ℓ R ε p i j z) =ᶠ[𝓝 X]
      (-8*Complex.I*z) • complexifyField (angularGreen ℓ R ε p i j) := by
    filter_upwards [h.around] with Y hy
    rw [h.frozen_div,hy.divergence,Pi.smul_apply,smul_eq_mul,complexifyField]
    push_cast
    ring
  rw [(traceP_local he ℓ).eq_of_nhds,traceP_smul_real (h.angular_smooth p i j) h.side,h.trace_angle]
  push_cast
  ring

theorem compress_frozen (p : Wave) (z : ℂ) (a : Axis N) :
    compress ℓ (frozenFlow ℓ R ε p i j z) a X =
      32*z*(pairSign i j a.1:ℂ)*(flowLead ℓ R ε p i j a.2 X:ℂ) := by
  have he : traceP ℓ (divP ℓ (frozenFlow ℓ R ε p i j z)) =ᶠ[𝓝 X]
      (-32*Complex.I*z) • complexifyField (flowScalar ℓ R ε p i j) :=
    h.around.mono fun _ hy ↦ hy.frozen_trace p z
  have hg := h.scalar_smooth p i j
  rw [compress_div h.side (h.frozen_smooth _ _ _ _),(pD_congr he ℓ a).eq_of_nhds,
    hg.cplx.p_scale h.side,hg.p_real h.side,smul_smul,Pi.smul_apply,smul_eq_mul,
    complexifyField,h.scalar_slope]
  push_cast
  linear_combination -32*z*↑(pairSign i j a.1)*↑(flowLead ℓ R ε p i j a.2 X)*Complex.I_sq

end OpenShell

end CoulombBEC
