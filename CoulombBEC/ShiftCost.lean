module

public import CoulombBEC.ShiftDerivative
public import CoulombBEC.DipoleProbability

/-!
# Total kinetic expense linear in the number of active probes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}

def tiltKinetic := trialBudget + 8*(orbitCost*outerVolume)
def markFoot (b : Box) (z : Q → Site) (X : Torus b.N) :=
  ∑ q, ∑ i, reached b.side 4 (site X i-z q)
def markPrice := 6 * bumpExpense (1/8) + 8 * bumpExpense (1/4)

theorem markPrice_nn : 0 ≤ markPrice :=
  add_nonneg (mul_nonneg (by norm_num) (bumpExpense_nn _))
    (mul_nonneg (by norm_num) (bumpExpense_nn _))

theorem tiltKinetic_nn : 0 ≤ tiltKinetic :=
  add_nonneg trialBudget_nn (mul_nonneg (by norm_num) (mul_pos orbitCost_pos outerVolume_pos).le)

theorem markFoot_nn (z : Q → Site) (X : Torus b.N) : 0 ≤ markFoot b z X :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ reached_nn _ _ _

theorem markFoot_pay {r : ℝ} (hr : 0 < r) (ht : r ≤ 1)
    (hl : 1 < b.side / 2) (z : Q → Site) (X : Torus b.N) :
    ∑ q, ∑ i, realDir b.side (sampleBump b.side r i (z q)) X ≤
      2*bumpExpense r * markFoot b z X := by
  simp only [markFoot,mul_sum]
  exact sum_le_sum fun q _ ↦ sum_le_sum fun i _ ↦
    (sampleBump_cost b.side_pos hr (ht.trans_lt hl) i (z q) X).trans
      (mul_le_mul_of_nonneg_left (reached_mono (fun hx ↦ by linarith only [ht,hx]))
        (mul_nonneg zero_le_two (bumpExpense_nn _)))

theorem ApartSites.marks_sq_gate (h : ApartSites b.side z) (q : Q) (i : Fin b.N)
    (X : Torus b.N) : markedPockets b z i X^2 * pocketGate b (z q) i X ^2 =
      pocketMark b (z q) i X^2 := by
  rw [pow_two (pocketGate ..),← mul_assoc,h.marks_gate]
  by_cases hm : pocketMark b (z q) i X = 0
  · simp [hm]
  rw [gate_inside hm,mul_one]

theorem ApartSites.pay_gate (h : ApartSites b.side z) (hu : ProbeTilt b u)
    (hl : 1 < b.side/2) (X : Torus b.N) :
    ∑ i, (∑ q, realDir b.side (gateTilt b z u i q) X) * markedPockets b z i X^2 ≤
      4*bumpExpense (1/4)*markFoot b z X + b.density * ∑ q, realDir b.side (u q) X := by
  simp only [sum_mul]
  rw [sum_comm]
  have hh := markFoot_pay (r:=1/4) (by norm_num) (by norm_num) hl z X
  refine le_trans ?_ (add_le_add (show 2*(∑ q, ∑ i, realDir b.side (pocketGate b (z q) i) X)
    ≤ 4*bumpExpense (1/4)*markFoot b z X by unfold pocketGate; linarith only [hh]) le_rfl)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  have hq := pocketMark_sum (z q) X
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show 2 * (∑ i, pocketMark b (z q) i X^2) ≤ b.density by
      linarith only [hq,pocketMass_le (z q) X,b.density_pos]) (realDir_nn ..)))
  rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (gateTilt_dir hu hl z i q X)
    (sq_nonneg _)).trans ?_
  rw [add_mul,← h.marks_sq_gate]
  exact add_le_add (mul_le_of_le_one_right (mul_nonneg zero_le_two (realDir_nn ..))
    ((h.marks_half i X).trans (by norm_num))) (le_of_eq (by ring))

theorem CloudDipoles.pay_law (h : CloudDipoles b z a μ e) (m : SpatialRule b s a μ)
    (hu : ProbeTilt b u) (i : Fin b.N) (X : Torus b.N) :
    ∑ y, realDir b.side (fun Y ↦ dipoleLaw b z a μ e u i Y y) X ≤
      4 * (orbitCost*outerVolume) + ∑ q, realDir b.side (gateTilt b z u i q) X := by
  have ht (y : J) := (shift_root_grad (m.orbit_smooth i y)
    (signedShift_smooth hu m.rad1 z μ e i y) b.side_pos X (h.shift m hu i y X)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.shift_cost m hu i y X) (sq_nonneg _)))
  refine (sum_le_sum fun y _ ↦ ht y).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,m.orbit_mass,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (m.orbit_price i X) (by norm_num)) le_rfl

theorem CloudDipoles.expense (h : CloudDipoles b z a μ e) (m : SpatialRule b s a μ)
    (hd : 1 ≤ b.density) (hu : ProbeTilt b u) (X : Torus b.N) :
    markExpense b.side trialBudget (markedPockets b z) (dipoleLaw b z a μ e u) X ≤
      markPrice * markFoot b z X + tiltKinetic * b.density * Fintype.card Q +
        2*b.density * ∑ q, realDir b.side (u q) X := by
  have ht (i : Fin b.N) := mul_le_mul_of_nonneg_right (add_le_add
    (le_refl trialBudget) (mul_le_mul_of_nonneg_left (h.pay_law m hu i X) zero_le_two))
    (sq_nonneg (markedPockets b z i X))
  rw [markExpense,sum_add_distrib,← mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((h.apart.marks_cost m.rad1 hd X).trans
    (markFoot_pay (by norm_num) (by norm_num) m.rad1 z X)) (by norm_num))
    (sum_le_sum fun i _ ↦ ht i)).trans ?_
  have hb := mul_le_mul_of_nonneg_left (h.apart.marks_sum X) tiltKinetic_nn
  unfold tiltKinetic at hb
  have hc := h.apart.pay_gate hu m.rad1 X
  simp only [mul_add,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  rw [markPrice,tiltKinetic]
  simp only [add_mul,mul_assoc] at hb hc
  linarith only [hb,hc]

end CoulombBEC
