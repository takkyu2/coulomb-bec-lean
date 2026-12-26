module

public import CoulombBEC.SheetComparison

/-!
# Setting the short time before choosing the transverse area
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

open Sway

variable {k n m : ℕ} [NeZero n] {g : Gate} {R K : ℝ} {a : Sway.Square k → Cell n}

variable {η : ℝ}

theorem tiny_mul (c : ℝ) (he : 0 < η) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c*t ≤ η := by
  have hh : Tendsto (fun t ↦ c*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ c*t := by fun_prop
    simpa only [mul_zero] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  exact hh.eventually_le_const he

theorem duration_exists (g : Gate) (he : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ g.horizon ∧ τ ≤ tubeTime ∧
      ∃ α : ℝ, 0 < α ∧ Turn.payment threshold α η (PathGrid.fee threshold * τ) Walk.localBill := by
  obtain ⟨α,h1,h2,h3⟩ := ((tiny_mul (16*threshold*Walk.localBill) he).and
    ((tiny_mul (16*threshold*Turn.recoverCost threshold) (by norm_num : (0:ℝ)<1/2)).and
      self_mem_nhdsWithin)).exists
  let M := threshold
  let L := PathGrid.fee M
  obtain ⟨τ,ha,hb,hc,hd,hu,hv⟩ := ((tiny_mul (4*M*L) he).and
    ((tiny_mul (32*M^3*L) he).and ((tiny_mul ((8*M+8*α⁻¹*M)*L) he).and
      ((tiny_mul 1 g.horizon_pos).and ((tiny_mul 1 tubeTime_pos).and self_mem_nhdsWithin))))).exists
  rw [one_mul] at hd hu
  refine ⟨τ,hv,hd,hu,α,h3,?_,?_,?_,?_,?_⟩
  · exact (mul_assoc _ _ _).symm.le.trans ha
  · exact (mul_assoc _ _ _).symm.le.trans hb
  · exact (mul_assoc _ _ _).symm.le.trans hc
  · linarith only [h1]
  linarith only [h2]

theorem tolerance_exists (he : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 8*δ ≤ η ∧ 12*buffer*δ ≤ η ∧ 128*threshold*δ ≤ η := by
  obtain ⟨δ,h1,h2,h3,h4,h5⟩ := ((tiny_mul 1 zero_lt_one).and ((tiny_mul 8 he).and
    ((tiny_mul (12*buffer) he).and ((tiny_mul (128*threshold) he).and self_mem_nhdsWithin)))).exists
  rw [one_mul] at h1
  exact ⟨δ,h5,h1,h2,h3,h4⟩

end Fluct

end CoulombBEC
