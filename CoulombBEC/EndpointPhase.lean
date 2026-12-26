module

public import CoulombBEC.AngularTrace

/-!
# Exact phase difference and a second-order error at the first endpoint
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ R ε : ℝ} {i j : Fin N} {X : Torus N} {p : Wave}

theorem phase_link (i j : Fin N) (p : Wave) (X : Torus N) :
    character (kick j p) X = waveFn p (relativeSite j i X) * character (kick i p) X := by
  rw [character_kick,character_kick,relativeSite,← wave_translate,sub_add_cancel]

theorem phase_gap (hl : 0 < ℓ) (i j : Fin N) (p : Wave) (X : Torus N) :
    ‖character (kick i p) X - character (kick j p) X‖ ≤ sep ℓ i j X * radius ℓ p := by
  have he := shiftBy_chord ℓ (siteLift ℓ (relativeSite j i X)) p
  rw [lift_shift hl,lift_norm hl,energy,← mul_pow,← sep,sep_swap ℓ i j X] at he
  rw [phase_link i j,← one_sub_mul,norm_mul,character_norm,mul_one,norm_sub_rev]
  exact le_of_sq_le_sq he (mul_nonneg (sep_nn hl _ _ _) (radius_nonneg _ _))

theorem lift_swap (hl : 0 < ℓ) (hr : sep ℓ i j X < ℓ/2) : liftPair ℓ j i X = -liftPair ℓ i j X := by
  have h : ‖-liftPair ℓ i j X‖ < ℓ/2 := by rw [norm_neg,liftPair,lift_norm hl]; exact hr
  have he := shift_lift_small hl h
  rw [shift_negative,liftPair,lift_shift hl,relativeSite,neg_sub] at he
  exact he

open scoped InnerProductSpace

namespace OpenShell
variable (h : OpenShell ℓ R ε i j X)
include h

theorem reverse : OpenShell ℓ R ε j i X :=
  ⟨h.toCutBand,h.ne.symm,by rw [sep_swap ℓ i j X]; exact h.inner,
    by rw [sep_swap ℓ i j X]; exact h.upper⟩

theorem arg (p : Wave) :
    pairArgument ℓ p i j X = ⟪liftPair ℓ i j X,point (mesh ℓ) p⟫_ℝ := by
  rw [← pairing,PiLp.inner_apply]
  simp only [h.coord,waveCoord,point,WithLp.ofLp_toLp,Real.inner_apply]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem arg_bound (p : Wave) : |pairArgument ℓ p i j X| ≤ sep ℓ i j X * radius ℓ p := by
  rw [h.arg,sep,← lift_norm h.side _]
  exact abs_real_inner_le_norm _ _

theorem coord_reverse (a : Three) : pairCoord ℓ j i a X = -pairCoord ℓ i j a X := by
  rw [h.reverse.coord,h.coord,lift_swap h.side (h.near.trans (by linarith [h.side]))]
  rfl

theorem arg_reverse (p : Wave) : pairArgument ℓ p j i X = -pairArgument ℓ p i j X := by
  rw [h.reverse.arg,h.arg,lift_swap h.side (h.near.trans (by linarith [h.side])),inner_neg_left]

theorem phase_expansion (hp : sep ℓ i j X * radius ℓ p ≤ 1) :
    ‖character (kick i p) X - character (kick j p) X -
      Complex.I * character (kick i p) X * (pairArgument ℓ p i j X:ℂ)‖ ≤
      sep ℓ i j X^2 * energy ℓ p := by
  let z := (↑(-pairArgument ℓ p i j X) : ℂ) * Complex.I
  have he : waveFn p (relativeSite j i X) = Complex.exp z := by
    rw [← lift_shift h.side (relativeSite j i X),shiftBy_phase]
    exact congrArg (fun y : ℝ ↦ Complex.exp ((y:ℂ)*Complex.I))
      ((h.reverse.arg p).symm.trans (h.arg_reverse p))
  have hz : ‖z‖ ≤ sep ℓ i j X * radius ℓ p := by simpa [z] using h.arg_bound p
  rw [phase_link i j,he,energy,← mul_pow]
  refine le_trans (le_of_eq ?_) ((Complex.norm_exp_sub_one_sub_id_le (hz.trans hp)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hz 2))
  refine Eq.trans ?_ (show ‖-((Complex.exp z - 1 - z) * character (kick i p) X)‖ =
      ‖Complex.exp z - 1 - z‖ by rw [norm_neg,norm_mul,character_norm,mul_one])
  congr 1
  unfold z
  push_cast
  ring

end OpenShell

end CoulombBEC
