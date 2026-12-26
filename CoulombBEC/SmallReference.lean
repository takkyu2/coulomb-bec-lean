module

public import CoulombBEC.PairedMeasurements
public import CoulombBEC.ReferenceMoments
public import CoulombBEC.SlabFrameChoice

/-!
# Retaining the full inverse-density gain after overlapping last cells
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

open Sway

variable {n m k : ℕ} [NeZero n] {g : Gate} {b : Box} (C : Corridor g b n m)

theorem shared_end (he : C.one.exitCell = C.two.exitCell) : 1 ≤ C.reference := by
  have ht : 0 = C.outside := by
    have hx : (C.left C.flat).gap (C.right C.flat) (m+1) = 0 := by
      rw [Curve.gap,left,right,C.stay,C.stay,show C.one.lifted (m+1) 0 =
        C.two.lifted (m+1) 0 from he]
      simp [spatial,siteRadius]
    exact le_antisymm (Curve.endGap_nn ..)
      (((min_le_right ..).trans (min_le_left ..)).trans_eq hx)
  have hu : C.endsFee = 1 := by rw [endsFee,← ht]; norm_num [decay]
  refine hu.ge.trans ?_
  change C.endsFee ≤ (C.left C.flat).score (C.right C.flat)
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ (decay.pos _ (Curve.sep_nn ..)).le)

def amplifier (τ : ℝ) := C.reference * exp (2 * C.sizeExpense τ)

theorem amp_pos (τ : ℝ) : 0 < C.amplifier τ := mul_pos C.reference_pos (exp_pos _)

theorem pref_pos (g : Gate) (τ : ℝ) : 0 < g.prefactor τ :=
  lt_of_lt_of_le (by norm_num) (g.prefactor_ge τ)

theorem residual_nn (τ : ℝ) (p : Prop) : 0 ≤ C.residual τ p := by
  have := pref_pos g τ
  have := C.size_pos τ
  have := flag_nn p
  unfold residual
  positivity

theorem ordinary_eq (τ : ℝ) : C.residual τ False =
    (3*g.prefactor τ*g.growth τ/b.density) * C.amplifier τ := by
  rw [residual,flag_no not_false,amplifier,sizeExpense]
  ring

theorem shared_le (τ : ℝ) (h : 1 ≤ b.density) (he : C.one.exitCell = C.two.exitCell) :
    C.residual τ True ≤ g.prefactor τ * (1+3*g.growth τ) * C.amplifier τ := by
  rw [residual,flag_yes trivial,amplifier,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pref_pos ..).le
  have hs : C.sizeExpense τ ≤ g.growth τ * C.reference :=
    mul_le_mul_of_nonneg_right (div_le_self (g.growth_pos τ).le h) C.reference_pos.le
  linarith only [C.shared_end he,hs]

end Corridor

end CoulombBEC
