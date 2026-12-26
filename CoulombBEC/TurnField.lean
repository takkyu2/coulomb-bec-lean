module

public import CoulombBEC.CurlDivergence
public import CoulombBEC.ShellForce
public import CoulombBEC.EndpointPhase

/-!
# Phase modulation of the circulation tensor and the force residual
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

def turnField (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a c : Three) :=
  (character (kick i p) : FieldFn N) * complexifyField (curlProfile ℓ R ε p i j a c)

def turnDiv (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a : Three) :=
  ∑ c, pD ℓ (i,c) (turnField ℓ R ε p i j a c)

def spinDot (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a : Three) (X : Torus N) :=
  ∑ c, waveCoord ℓ p c * curlProfile ℓ R ε p i j a c X

def rawPair (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a : Three) (X : Torus N) :=
  -6 * (waveCoord ℓ p a:ℂ) * character (kick i p) X * forceProj ℓ R ε p i j X -
    2 * (character (kick i p) X - character (kick j p) X) *
      pD ℓ (i,a) (forceProj ℓ R ε p i j) X

def rawTurn (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a : Three) (X : Torus N) :=
  rawPair ℓ R ε p i j a X - 2 * turnDiv ℓ R ε p i j a X

theorem CutBand.turn_smooth (h : CutBand ℓ R ε) (p : Wave) (i j : Fin N) (a c : Three) :
    BoxSmooth ℓ (turnField ℓ R ε p i j a c) :=
  (BoxSmooth.phase _ _).mul (h.curl_smooth p i j a c).cplx

theorem turnField_swap (ℓ R ε : ℝ) (p : Wave) (i j : Fin N) (a c : Three) :
    turnField ℓ R ε p i j c a = -turnField ℓ R ε p i j a c := by
  rw [turnField,curlProfile_swap]
  funext X
  simp [turnField,complexifyField]

theorem OpenShell.turn_div (h : OpenShell ℓ R ε i j X) (p : Wave) (a : Three) :
    turnDiv ℓ R ε p i j a X =
      character (kick i p) X * ((spinDot ℓ R ε p i j a X : ℂ) -
        Complex.I * ↑(skewLead ℓ R ε p i j a X)) := by
  rw [turnDiv,Finset.sum_apply,spinDot,← h.curl_div,Complex.ofReal_sum,Complex.ofReal_sum,
    mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  have hh := h.curl_smooth p i j a c
  rw [turnField,(BoxSmooth.phase _ _).p_mul hh.cplx h.side,phase_pD,kick_coord,ite_eq_left rfl,
    hh.p_real h.side]
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,complexifyField,Complex.ofReal_mul]
  ring

def phaseDefect (ℓ : ℝ) (p : Wave) (i j : Fin N) (X : Torus N) :=
  character (kick i p) X - character (kick j p) X -
    Complex.I * character (kick i p) X * (pairArgument ℓ p i j X:ℂ)

theorem OpenShell.cancel_spin (h : OpenShell ℓ R ε i j X) (p : Wave) (a : Three) :
    rawTurn ℓ R ε p i j a X - 2*Complex.I*character (kick i p) X*↑(flowLead ℓ R ε p i j a X) =
      -2 * (phaseDefect ℓ p i j X * pD ℓ (i,a) (forceProj ℓ R ε p i j) X +
        character (kick i p) X * ↑(spinDot ℓ R ε p i j a X)) := by
  rw [rawTurn,rawPair,h.turn_div,h.proj,h.proj_derivative,phaseDefect,slopeKernel,flowLead,skewLead]
  push_cast
  ring

end CoulombBEC
