module

public import CoulombBEC.GridPacket

/-!
# A bound for the logarithmic slope preserved by adding positive translates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ι : Type} {ℓ : ℝ}

def jetVector (dU : Axis N → FieldFn N) (X : Torus N) : EuclideanSpace ℂ (Axis N) :=
  WithLp.toLp 2 (fun a ↦ dU a X)

theorem jetVector_sq (dU : Axis N → FieldFn N) (X : Torus N) :
    ‖jetVector dU X‖^2 = jetEnergy dU X := EuclideanSpace.norm_sq_eq _

theorem cell_vector_le (hl : 1 ≤ ℓ) (i : Fin N) (X : Torus N) :
    ‖jetVector (cellJet ℓ i) X‖ ≤ Real.sqrt cellSlope * ‖cellAmp ℓ i X‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [jetVector_sq,mul_pow,Real.sq_sqrt cell_constants.2.2]
  exact cell_grad hl i X

theorem grid_vector (ℓ a : ℝ) (s : Finset ι) (z : ι → Site) (i : Fin N) (X : Torus N) :
    jetVector (gridJet ℓ a s z i) X =
      (a:ℂ) • ∑ j ∈ s, (jetVector (cellJet ℓ i) (X - place i (z j)) +
        jetVector (cellJet ℓ i) (X + place i (z j))) := by
  ext k
  simp only [jetVector,WithLp.ofLp_toLp,WithLp.ofLp_smul,WithLp.ofLp_sum,
    WithLp.ofLp_add,Pi.smul_apply,Finset.sum_apply,Pi.add_apply,smul_eq_mul]
  exact mod_packet ℓ a s z i X (fun p ↦ component ℓ (kick i p) k)

theorem grid_grad (hl : 1 ≤ ℓ) {a : ℝ} (ha : 0 ≤ a)
    (s : Finset ι) (z : ι → Site) (i : Fin N) (X : Torus N) :
    jetEnergy (gridJet ℓ a s z i) X ≤ cellSlope * ‖gridAmp ℓ a s z i X‖^2 := by
  have hq : ‖jetVector (gridJet ℓ a s z i) X‖ ≤
      Real.sqrt cellSlope * ‖gridAmp ℓ a s z i X‖ := by
    rw [grid_vector,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
      grid_norm ℓ ha,mul_left_comm (Real.sqrt cellSlope),mul_sum]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum ?_)) ha
    intro j _
    rw [pairAmp,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (cell_vector_le hl i _) (cell_vector_le hl i _))
  have hh := pow_le_pow_left₀ (norm_nonneg _) hq 2
  rwa [jetVector_sq,mul_pow,Real.sq_sqrt cell_constants.2.2] at hh

end CoulombBEC
