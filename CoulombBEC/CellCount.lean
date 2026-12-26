module

public import CoulombBEC.CubeLogSlope

/-!
# Local particle count with a Dirichlet bound independent of the box size
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {N : ℕ} {ℓ : ℝ}

def cellSet (ℓ : ℝ) := offsets (cubeWave ⌈ℓ⌉₊)
def cellLaw (ℓ : ℝ) := offsetLaw (cubeWave ⌈ℓ⌉₊) (cubeWeight ⌈ℓ⌉₊)
def cellAmp (ℓ : ℝ) (i : Fin N) := trigSum (cellSet ℓ) (kick i) (cellLaw ℓ)
def cellJet (ℓ : ℝ) (i : Fin N) := packetJet ℓ (cellSet ℓ) (kick i) (cellLaw ℓ)
def cellCount (ℓ : ℝ) (X : Torus N) := softCount (cellSet ℓ) (cellLaw ℓ) X

def cellScale := 256*(1 + cubeEnergy)^2
def cellSlope := 8*cubeLogCost + cubeEnergy
def cellTax := crowdTax cellSlope

theorem cell_constants : 0 ≤ cellScale ∧ 0 ≤ cellTax ∧ 0 ≤ cellSlope := by
  have := shellConstant_pos
  unfold cellScale cellTax crowdTax cellSlope packetCost cubeEnergy cubeLogCost
  exact ⟨by positivity,by positivity,by positivity⟩

theorem cell_count_nn (ℓ : ℝ) (X : Torus N) : 0 ≤ cellCount ℓ X := count_nn _ _ _

theorem cell_count_cont (ℓ : ℝ) : Continuous (cellCount ℓ (N := N)) := count_cont _ _

theorem cell_obs (ℓ : ℝ) (i : Fin N) : Observable ℓ (cellAmp ℓ i) (cellJet ℓ i) :=
  trig_observable ℓ _ _ _

theorem cell_select (hl : 1 ≤ ℓ) (i : Fin N) (X : Torus N) :
    selectionEnergy ℓ (cellSet ℓ) (kick i) (cellLaw ℓ) X ≤
    cellSlope * ‖cellAmp ℓ i X‖^2 := (cube_seed hl).selection i X (cube_log_cost hl i X)

theorem cell_amp_le (hl : 1 ≤ ℓ) (i : Fin N) (X : Torus N) : ‖cellAmp ℓ i X‖ ≤ 1 := by
  have hb := (cube_seed hl).balanced i
  refine (norm_sum_le _ _).trans (le_trans ?_ hb.total.le)
  refine sum_le_sum fun p hp ↦ ?_
  rw [norm_mul,character_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,cellLaw,abs_of_nonneg (hb.weights p hp)]

theorem cell_grad (hl : 1 ≤ ℓ) (i : Fin N) (X : Torus N) :
    jetEnergy (cellJet ℓ i) X ≤ cellSlope * ‖cellAmp ℓ i X‖^2 := by
  refine le_trans ?_ (cell_select hl i X)
  have h1 : 0 ≤ jetEnergy (cellJet ℓ i) X := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ packetSpread ℓ (cellSet ℓ) (kick i) (cellLaw ℓ) :=
    sum_nonneg fun p hp ↦ mul_nonneg (((cube_seed hl).balanced i).weights p hp)
      (by rw [kick_energy]; exact energy_nonneg _ _)
  change _ ≤ 2 * jetEnergy (cellJet ℓ i) X +
    ‖cellAmp ℓ i X‖^2 * packetSpread ℓ (cellSet ℓ) (kick i) (cellLaw ℓ)
  linarith [mul_nonneg (sq_nonneg ‖cellAmp ℓ i X‖) h2]

variable {b : Box} {ψ : Amp b.N} {F U : FieldFn b.N} {dU : Axis b.N → FieldFn b.N}

theorem Ground.cell_form (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hu : Observable b.side U dU) :
    expect F (fun X ↦ cellCount b.side X ^ 2 * ‖U X‖^2) ≤
      cellScale * b.density * (expect F (jetEnergy dU) +
        cellTax * expect F (fun X ↦ cellCount b.side X * ‖U X‖^2)) := by
  have hc := cube_seed hl
  refine (h.count_form hl hd hF hu hc.balanced (cell_select hl)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg
    (expect_nonneg _ fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg cell_constants.2.1 (expect_nonneg _ fun _ ↦
      mul_nonneg (cell_count_nn _ _) (sq_nonneg _))))
  refine (mul_le_mul_of_nonneg_left hc.cost (by positivity : (0:ℝ) ≤ 32*b.N)).trans_eq ?_
  rw [cellScale,Box.density,Box.volume]
  ring

end CoulombBEC
