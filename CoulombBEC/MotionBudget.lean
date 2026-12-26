module

public import CoulombBEC.ResidualBudget
public import CoulombBEC.RemovedCore

/-!
# The two transport contributions independent of the physical force
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {ψ : Amp b.N} {P : ℝ}

def motionCoeff (d t : ℝ) := 6 * (flowConstant * stressUnit t) / d

theorem flow_scale (b : Box) (p : Wave) :
    flowScale b p = motionCoeff b.density (energy b.side p) := by
  unfold flowScale motionCoeff stressUnit pairFactor
  ring

def motionExpense (d R t : ℝ) := 3 * (motionCoeff d t * 1536 * R^2)^2

namespace WaveFrame
variable (A : WaveFrame b.side ψ)

def transportExpense (d R P t : ℝ) :=
  (3 * motionCoeff d t * 1536) * (48 * motionCoeff d t * kineticExpense d R P)

theorem kinetic_cap (h : Ground b ψ) (hl : 1 ≤ b.side) (hp : 1 ≤ P)
    (hd : P^7 ≤ b.density) (hs : ShortMode b.side R p) (hn : p ≠ 0) :
    FieldCap b R p A.val (fun ε ↦ A.kineticField (flowJet b R p ε))
      (b.N * transportExpense b.density R P (energy b.side p)) := by
  have ha := A.kineticEnvelope_budget h hl hp hd hs.pos (by linarith [hs.strict])
  have hu := flowScale_pos b hn
  have hg := (ha.scale (by positivity : 0 ≤ 48*flowScale b p)).scale
    (by positivity : 0 ≤ 3*flowScale b p*1536)
  refine FieldCap.uniform (hg.weaken (le_of_eq (by rw [transportExpense,← flow_scale]; ring))) ?_
  filter_upwards [h.nonvanishing A.base] with X hx
  intro ε hε
  rw [flowJet_eq hε]
  exact A.kinetic_control hx hε.local_pairs le_rfl hu

theorem norm_budget (h : Ground b ψ) :
    IntBudget volume (fun X ↦ ‖A.val X‖^2) 1 :=
  ⟨normSq_int A.base.lp,(A.base.mass_eq.trans h.2.2.1).le⟩

theorem motion_cap (h : Ground b ψ) (hn : p ≠ 0) (R : ℝ) :
    FieldCap b R p A.val (fun ε ↦ A.transportVector (flowJet b R p ε))
      (b.N * motionExpense b.density R (energy b.side p)) := by
  let B := flowScale b p * 1536 * R^2
  have hg := (A.norm_budget h).scale (by positivity : 0 ≤ 3 * b.N * B^2)
  refine FieldCap.uniform (hg.weaken (le_of_eq (by
    unfold B; rw [motionExpense,← flow_scale]; ring))) (Eventually.of_forall fun X ε hε ↦ ?_)
  rw [flowJet_eq hε]
  refine (vectorPower_mul (closeJet b R ε p hε).val A.val X).trans_le ?_
  have hu : vectorPower (closeJet b R ε p hε).val X ≤ 3 * b.N * B^2 := by
    refine (vectorPower_three _ X (fun _ ↦ B^2) (fun a ↦
      pow_le_pow_left₀ (norm_nonneg _) (hε.local_pairs.value (flowScale_pos b hn).le X a) 2)).trans_eq ?_
    simp [nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)

end WaveFrame

end CoulombBEC
