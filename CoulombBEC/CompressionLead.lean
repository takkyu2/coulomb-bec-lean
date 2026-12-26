module

public import CoulombBEC.PhaseTransport

/-!
# Exact leading coefficient and inverse-radius error for each ordered pair
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {δ R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}

def mainCompression (b : Box) (δ ε : ℝ) (p : Wave) (i j : Fin b.N)
    (a : Axis b.N) (X : Torus b.N) :=
  Complex.I*(pairFactor b:ℂ)*character (kick i p) X*(pairSign i j a.1:ℂ)*
    (flowLead b.side δ ε p i j a.2 X:ℂ)

namespace SmallBand
variable (h : SmallBand b.side δ ε p)
include h

theorem freeze_locally (hg : isolation b.side (ε/2) i j X < 1/2) (a : Axis b.N) :
    closeFlow b δ ε p (i,j) a =ᶠ[𝓝 X]
      (frozenFlow b.side δ ε p i j (flowUnit b * character (kick i p) X) +
       opposite i j (phasePart b δ ε p i j X)) a := by
  filter_upwards [gate_on b.side_pos (half_pos h.small) hg] with Y hy
  simp only [closeFlow,opposite,flowPart,phasePart,frozenError,frozenFlow,complexifyField,
    Pi.add_apply,Pi.smul_apply,Pi.mul_apply,Pi.sub_apply,smul_eq_mul,hy,Complex.ofReal_one]
  ring

theorem compression_lead (hx : OpenShell b.side δ ε i j X)
    (hg : isolation b.side (ε/2) i j X < 1/2) (a : Axis b.N) :
    ‖compress b.side (closeFlow b δ ε p (i,j)) a X - mainCompression b δ ε p i j a X‖ ≤
      6*freezeCost*stressScale b p*radius b.side p/sep b.side i j X := by
  have hs : sep b.side i j X ≤ δ := by linarith [hx.upper,h.pos]
  have hu (c : Axis b.N) : BoxSmooth b.side (opposite i j (phasePart b δ ε p i j X) c) :=
    (h.phasePart_smooth i j X c.2).scale _
  have hf := h.toCutBand.frozen_smooth p i j (flowUnit b * character (kick i p) X)
  rw [(compress_congr (h.freeze_locally hg) _ a).eq_of_nhds,compress_add b.side_pos hf hu,
    Pi.add_apply,hx.compress_frozen]
  have he : 32*(flowUnit b * character (kick i p) X)*(pairSign i j a.1:ℂ)*
      (flowLead b.side δ ε p i j a.2 X:ℂ) = mainCompression b δ ε p i j a X := by
    unfold mainCompression flowUnit
    ring
  rw [he,add_sub_cancel_left]
  exact h.thaw_control hx.nonzero hs a

theorem compression_cap (hp : p ≠ 0) (hne : i ≠ j) (hr : 0 < sep b.side i j X)
    (a : Axis b.N) :
    ‖compress b.side (closeFlow b δ ε p (i,j)) a X‖ ≤ flowScale b p / sep b.side i j X^2 := by
  by_cases he : (i,j) ∈ nearSet b.side (ε/2) δ X
  · have hv := h.local_pairs.estimates X (i,j) he hr
    have hu := (nearSet_family _ _ _ _ _ he).1.unit_reach a.1
    exact (hv.compress_bound a).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (flowScale_pos _ hp).le (pow_le_one₀
        (reach_nn b.side_pos _ _ _) hu)) (sq_nonneg _))
  rw [compress_zero (h.flow_off X (i,j) (by simp [pairSet,hne]) he),norm_zero]
  exact div_nonneg (flowScale_pos _ hp).le (sq_nonneg _)

end SmallBand

end CoulombBEC
