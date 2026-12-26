module

public import CoulombBEC.HardyCoefficient
public import CoulombBEC.PairJet

/-!
# A regularized drift centered on a configuration of spectators
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {i : Fin N} {ε R ℓ : ℝ}

theorem lipRamp_zero (hr : 0 < R) {r : ℝ} (h : R ≤ r) : lipRamp R (r^2) = 0 := by
  exact max_eq_left (sub_nonpos.mpr ((one_le_div (sq_pos_of_pos hr)).mpr
    (pow_le_pow_left₀ hr.le h 2)))

theorem hardyVector_zero (hr : 0 < R) (ε : ℝ) {x : Space} (h : R ≤ ‖x‖) :
    hardyVector R ε x = 0 := by
  simp [hardyVector,hardyScale,lipRamp_zero hr h]

theorem hardyPartial_zero (hr : 0 < R) (ε : ℝ) (a : Three) {x : Space} (h : R ≤ ‖x‖) :
    hardyPartial R ε a x = 0 := by
  simp [hardyPartial,hardyScale,hardySlope,lipRamp_zero hr h]

def hardyField (ℓ R ε : ℝ) (i : Fin N) (a : Three) (X : Torus N) :=
  ∑ j ∈ univ.erase i, hardyVector R ε (liftPair ℓ i j X) a

def hardyDiagonal (ℓ R ε : ℝ) (i : Fin N) (a : Three) (X : Torus N) :=
  ∑ j ∈ univ.erase i, hardyPartial R ε a (liftPair ℓ i j X)

theorem hardy_jet (hl : 0 < ℓ) (hr : 0 < R) (hs : R < ℓ/2) (hε : 0 < ε) (i : Fin N)
    (a : Three) :
    ScalarJet ℓ (i,a) (hardyField ℓ R ε i a) (hardyDiagonal ℓ R ε i a) := by
  have hc : Continuous (fun x ↦ hardyVector R ε x a) := by
    simp only [hardyVector,hardyScale,lipRamp,PiLp.smul_apply,smul_eq_mul]
    fun_prop (disch := intro x; positivity)
  have hd : Continuous (hardyPartial R ε a) := by
    unfold hardyPartial hardyScale hardySlope lipRamp
    fun_prop (disch := intro x; positivity)
  apply ScalarJet.sum
  intro j hj
  exact short_jet hl hs (ne_of_mem_erase hj).symm hc hd
    (fun x hx ↦ by rw [hardyVector_zero hr ε hx]; rfl)
    (fun _ hx ↦ hardyPartial_zero hr ε a hx) (hardyPartial_deriv hr hε a)

theorem hardy_sum (R ε : ℝ) (x : Space) :
    ∑ a, hardyPartial R ε a x =
      3*hardyScale R ε (‖x‖^2) + 2 * ‖x‖^2 * hardySlope R ε (‖x‖^2) := by
  simp only [hardyPartial,sum_add_distrib,← sum_mul,← mul_sum,coord_sum_sq,sum_const,
    card_univ,nsmul_eq_mul,Three,Fintype.card_fin,Nat.cast_ofNat]

end CoulombBEC
