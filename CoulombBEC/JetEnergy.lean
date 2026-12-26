module

public import CoulombBEC.ChargeObservable

/-!
# Form bounds for marked particles in position variables
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {U F : FieldFn N} {dU : Axis N → FieldFn N}

def jetEnergy (dU : Axis N → FieldFn N) (X : Torus N) := ∑ a, ‖dU a X‖^2

theorem Observable.energy_cont (hu : Observable ℓ U dU) : Continuous (jetEnergy dU) :=
  continuous_finsetSum _ fun a _ ↦ (hu.cont.2 a).norm.pow _

theorem Observable.energy_int (hu : Observable ℓ U dU) (hF : MemLp F 2 volume) :
    expect F (jetEnergy dU) = ∑ a, pairing F (dU a) (dU a) := by
  simp only [pairing_self]
  exact expect_sum hF _ (fun a _ ↦ (hu.cont.2 a).norm.pow _)

theorem expect_weight {G : Torus N → ℝ} :
    expect F (fun X ↦ G X * ‖U X‖^2) = expect (fun X ↦ U X * F X) G := by
  simp only [expect,_root_.norm_mul,mul_pow,mul_assoc]

def JetBound (ℓ C : ℝ) (F : FieldFn N) (H : Torus N → ℝ) : Prop :=
  ∀ {U : FieldFn N} {dU}, Observable ℓ U dU →
    expect F (fun X ↦ H X * ‖U X‖^2) ≤ C * expect F (jetEnergy dU)

def tagCost (N : ℕ) := 8 * (N:ℝ) * (packetCost + 1/2)

def pressure (ℓ : ℝ) (i : Fin N) (X : Torus N) := chargeValue ℓ i X - tagCost N

variable {b : Box} {G : FieldFn b.N} {g : Amp b.N}

theorem continuous_pressure (hℓ : 0 < ℓ) (i : Fin N) : Continuous (pressure ℓ i) :=
  (continuous_chargeValue hℓ i).sub continuous_const

theorem Ground.pressure (h : Ground b g) (hl : 1 ≤ b.side) (hG : RealWave G g)
    (I : Finset (Fin b.N)) :
    JetBound b.side (8*b.N) G (fun X ↦ ∑ i ∈ I, CoulombBEC.pressure b.side i X) := by
  intro U dU hu
  obtain ⟨w,hw,hw'⟩ := hu.real_wave h.1 hG
  have he := h.bottom.charges hl hw I
  rw [h.observed_form hG hu hu hw' hw',← hu.energy_int hG.lp] at he
  rw [expect_weight]
  simp only [CoulombBEC.pressure,sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [expect_sub hw'.lp (continuous_finsetSum _ (fun i _ ↦ continuous_chargeValue b.side_pos i))
    continuous_const,expect_sum hw'.lp _ (fun i _ ↦ continuous_chargeValue b.side_pos i),
    expect_const,hw'.mass_eq]
  simp only [hw'.charge_expect b.side_pos hw,tagCost]
  linear_combination he

end CoulombBEC
