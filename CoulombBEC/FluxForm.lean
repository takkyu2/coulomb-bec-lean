module

public import CoulombBEC.WaveIdentity

/-!
# Duality against the gradient of a relative excitation
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

namespace WaveFrame

variable {b : Box} {ψ z : Amp b.N}
  (A : WaveFrame b.side ψ) (B : WaveFrame b.side z)
  {U : FieldFn b.N}

theorem rel_form (h : Ground b ψ) (hz : Domain b.side z) :
    (∀ a, MemLp (A.rel B a) 2 volume) ∧
      ∑ a, normSq (A.rel B a) ≤ shiftForm b.side (form b.side ψ) z z :=
  h.relative_l2 hz A.base B.base A.first B.first

theorem flux_pair (h : Ground b ψ) (a : Axis b.N) (hu : BoundedWave U) :
    A.flux B a U = wavePair (A.rel B a) (U * A.val) := by
  rw [flux,testPair_apply,testPair_apply,wavePair]
  erw [← integral_add ((conjugate_lp (B.first a).lp).integrable_mul (hu.lp A.base.lp))
    ((conjugate_lp B.base.lp).integrable_mul (hu.lp (A.first a).lp))]
  refine integral_congr_ae ?_
  filter_upwards [h.nonvanishing A.base,h.real_position A.base,
    h.imag_momentum (A.first a)] with X hn he hi
  simp only [Pi.mul_apply,rel,relativeGrad,map_sub,map_mul,map_div₀,he,hi]
  field_simp
  ring

theorem flux_vec_bound (h : Ground b ψ) (hz : Domain b.side z)
    {V : Axis b.N → FieldFn b.N} (hv : ∀ a, MemLp (V a) 2 volume) :
    ‖∑ a, wavePair (A.rel B a) (V a)‖^2 ≤
      shiftForm b.side (form b.side ψ) z z * ∑ a, normSq (V a) := by
  obtain ⟨hr,hc⟩ := A.rel_form B h hz
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f := fun a ↦ normSq (A.rel B a))
    (g := fun a ↦ normSq (V a)) (fun _ _ ↦ normSq_nn _) (fun _ _ ↦ normSq_nn _)
    (fun a _ ↦ ?_)).trans (mul_le_mul_of_nonneg_right hc
      (sum_nonneg fun _ _ ↦ normSq_nn _))
  rw [wavePair_eq (hr a) (hv a),waveNorm_eq (hr a),waveNorm_eq (hv a),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

end WaveFrame

end CoulombBEC
