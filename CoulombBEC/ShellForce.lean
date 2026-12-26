module

public import CoulombBEC.CompressionLead

/-!
# The real directional derivative and its signed coordinate derivative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def forceAxis (ℓ R ε : ℝ) (i j : Fin N) (a : Three) :=
  pD ℓ (i,a) (complexifyField (bandGreen ℓ R ε i j))

def forceProj (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) :=
  ∑ c, (waveCoord ℓ p c : ℂ) • forceAxis ℓ R ε i j c

def slopeKernel (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (X : Torus N) :=
  pairArgument ℓ p i j X * bandGreen ℓ R ε i j X ^ 3

theorem CutBand.proj_smooth (h : CutBand ℓ R ε) (p : Wave) (i j : Fin N) :
    BoxSmooth ℓ (forceProj ℓ R ε p i j) :=
  BoxSmooth.sum fun c _ ↦ ((h.smooth i j).cplx.p (i,c)).scale _

theorem CutBand.slope_smooth (h : CutBand ℓ R ε) (p : Wave) (i j : Fin N) :
    BoxSmooth ℓ (slopeKernel ℓ R ε p i j) := by
  have hg := h.smooth i j
  unfold slopeKernel
  simp only [show ∀ z : ℝ, z^3 = z*z*z from fun _ ↦ by ring]
  exact (pairArgument_smooth h.side p i j).mul ((hg.mul hg).mul hg)

namespace OpenShell
variable (h : OpenShell ℓ R ε i j X)
include h

theorem proj (p : Wave) : forceProj ℓ R ε p i j X = Complex.I * (slopeKernel ℓ R ε p i j X:ℂ) := by
  rw [forceProj,Finset.sum_apply,slopeKernel,← pairing,Complex.ofReal_mul,Complex.ofReal_sum,sum_mul,
    mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [forceAxis,(h.smooth i j).p_real h.side,Pi.smul_apply,smul_eq_mul,complexifyField,
    h.d_green,pairSign,ite_true,ite_eq_right h.ne]
  push_cast
  ring

theorem proj_derivative (p : Wave) (a : Three) :
    pD ℓ (i,a) (forceProj ℓ R ε p i j) X =
      ((waveCoord ℓ p a * bandGreen ℓ R ε i j X^3 - 3 * pairArgument ℓ p i j X *
        pairCoord ℓ i j a X * bandGreen ℓ R ε i j X^5:ℝ) : ℂ) := by
  have he : forceProj ℓ R ε p i j =ᶠ[𝓝 X]
      Complex.I • complexifyField (slopeKernel ℓ R ε p i j) :=
    h.around.mono fun _ hy ↦ hy.proj p
  have hg := h.slope_smooth p i j
  rw [(pD_congr he ℓ (i,a)).eq_of_nhds,hg.cplx.p_scale h.side,hg.p_real h.side,smul_smul,
    mul_neg,Complex.I_mul_I,neg_neg,one_smul,complexifyField]
  have hd := ((h.angle (i,a) p).mul ((h.G (i,a)).pow 3)).eq
  congr 1
  exact hd.trans (by simp [pairSign,h.ne]; ring)

end OpenShell

end CoulombBEC
