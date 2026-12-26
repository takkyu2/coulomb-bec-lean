module

public import CoulombBEC.Orientation

/-!
# The logarithmic gradient of all form-domain tests is controlled by excitation energy
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ z : Amp b.N} {A B : FieldFn b.N} {D J : Axis b.N → FieldFn b.N}

def relativeGrad {N : ℕ} (F G P Q : FieldFn N) : FieldFn N :=
  fun X ↦ Q X - P X / F X * G X

theorem Ground.relative_l2 (h : Ground b ψ) (hz : Domain b.side z)
    (ha : RealWave A ψ) (hb : RealWave B z)
    (hd : ∀ i, RealWave (D i) (momentum b.side i ψ))
    (hj : ∀ i, RealWave (J i) (momentum b.side i z)) :
    (∀ i, MemLp (relativeGrad A B (D i) (J i)) 2 volume) ∧
      ∑ i, normSq (relativeGrad A B (D i) (J i)) ≤
        shiftForm b.side (form b.side ψ) z z := by
  let U := fun i X ↦ optimal (A X) (B X) (D i X) (J i X)
  have hu (i) : RealCoeffs (U i) :=
    ha.reality.optimalField hb.reality (hd i).reality (hj i).reality
  have he (i) : (fun X ↦ U i X*A X) =ᵐ[volume] relativeGrad A B (D i) (J i) := by
    filter_upwards [h.nonvanishing ha,h.real_position ha,h.imag_momentum (hd i)] with X hx hx' hy
    simp only [relativeGrad,U,optimal,hx',hy]
    field_simp
    ring
  obtain ⟨hl,hc⟩ := clipped_l2 hu ha.reality ha.lp (h.clipped_bound hz ha hb hd hj)
  refine ⟨fun i ↦ (memLp_congr_ae (he i)).mp (hl i), le_trans (le_of_eq ?_) hc⟩
  refine sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards [he i] with X hx
  rw [← hx]

theorem Domain.momentum_fields {N : ℕ} {ℓ : ℝ} {f : Amp N} (hf : Domain ℓ f) :
    ∃ P : Axis N → FieldFn N, ∀ i, RealWave (P i) (momentum ℓ i f) := by
  choose P hp using fun i ↦ (hf.momentum_sq i).represent
  exact ⟨P,hp⟩

end CoulombBEC
