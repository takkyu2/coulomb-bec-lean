module

public import CoulombBEC.PathEvents
public import CoulombBEC.ScheduleBounds

/-!
# A tilted interval ending at the last time, uniformly over all starting times
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {n : ℕ} {m : ℕ+} {b : Box} {τ s ρ E D : ℝ}
    {F : FieldFn b.N} {U : Torus b.N → ℝ}

def switchTilt (U : Torus b.N → ℝ) (a : Bool) := if a then U else 0
def switchFee (D : ℝ) (a : Bool) := if a then D else 0

theorem Bottom.switch (h : Bottom b E) (hl : 1 < b.side/2) (hu : BoxSmooth b.side U)
    (hb : TestFloor b.side (E-D) (pointEnergy b - realDir b.side U)) :
    TiltFamily b E (switchTilt U) (switchFee D) := by
  constructor
  · rintro (_|_)
    · exact BoxSmooth.const _ _
    · exact hu
  · rintro (_|_)
    · simpa only [switchFee,switchTilt,Bool.false_eq_true,ite_false,sub_zero] using h.plainFloor hl
    · exact hb

def tailTimes (k : Fin (n+2)) : TimeRange (n+1) :=
  ⟨k,Fin.last _,Fin.le_last _⟩

def tailSwitch (k : Fin (n+2)) (i : Fin (n+1)) := decide ((tailTimes k).active i)

theorem switch_telescope (k : Fin (n+2)) (y : Fin (n+2) → Sites b.N m) :
    pathDiff (fun i ↦ gridWave (switchTilt U (tailSwitch k i)) m) y =
      U (meshConfig (y (Fin.last (n+1)))) - U (meshConfig (y k)) := by
  refine Eq.trans ?_ ((tailTimes k).telescope (fun l ↦ U (meshConfig (y l))))
  apply sum_congr rfl
  intro i _
  by_cases hi : (tailTimes k).active i
  · simp [gridWave,switchTilt,tailSwitch,hi]
  · simp [gridWave,switchTilt,tailSwitch,hi]

theorem switch_bound (h : TiltCost b E s ρ 1 m (switchTilt U) (switchFee D))
    (hs : 0 < s) (ht : n*s ≤ 1) (u : Sites b.N m → ℝ) (hu : rms u = 1)
    (k : Fin (n+2)) :
    (𝔼 y, ensemble b E s ρ u y *
      exp (U (meshConfig (y (Fin.last (n+1)))) - U (meshConfig (y k)))) ≤ exp (|D|+2) := by
  have hh := h n u u (tailSwitch k)
  simp_rw [switch_telescope,hu,mul_one] at hh
  refine hh.trans (exp_le_exp.mpr ?_)
  have hm : ∀ i : Fin n, s * (switchFee D (tailSwitch k i.castSucc) + 1) ≤ s * (|D|+1) := by
    intro i
    apply mul_le_mul_of_nonneg_left _ hs.le
    apply add_le_add_left
    unfold switchFee
    split
    · exact le_abs_self _
    · exact abs_nonneg _
  have ha := sum_le_sum (s:=univ) fun i _ ↦ hm i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc] at ha
  linarith only [ha,mul_le_of_le_one_left (show 0 ≤ |D|+1 by positivity) ht]

theorem Bottom.grid_switch (h : Bottom b E) (hl : 1 < b.side/2) (hu : BoxSmooth b.side U)
    (hb : TestFloor b.side (E-D) (pointEnergy b - realDir b.side U)) (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ E F, ∀ k : Fin (j.n+2), j.average E
      (fun y ↦ exp (U (meshConfig (j.finish y)) - U (meshConfig (y k)))) ≤ exp (|D|+2) := by
  filter_upwards [grid_constants hτ ((h.switch hl hu hb).cost hl zero_lt_one),
    grid_ready b τ E F] with j hj hv k
  exact switch_bound hj (j.step_pos hτ) ((j.inner_duration hτ).trans ht) j.u hv.1.1.rms_eq k

end CoulombBEC
