module

public import CoulombBEC.GaugeCurrent

/-!
# A current inequality with the exact ground-state Dirichlet cost
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ z : Amp b.N} {v w : Axis b.N → Amp b.N}
    {F G : FieldFn b.N} {U : Axis b.N → FieldFn b.N}

theorem bounded_scale {N : ℕ} {A : FieldFn N}
    (ha : ∃ C : ℝ, ∀ X, ‖A X‖ ≤ C) (t : ℝ) :
    ∃ C : ℝ, ∀ X, ‖(t:ℂ)*A X‖ ≤ C := by
  obtain ⟨C,hC⟩ := ha
  exact ⟨‖(t:ℂ)‖*C,fun X ↦ (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left (hC X) (norm_nonneg _))⟩

theorem Ground.gauge_scale (h : Ground b ψ) (hz : Domain b.side z)
    (hF : RealWave F ψ) (hG : RealWave G z) (hu : ∀ i, ∃ C : ℝ, ∀ X, ‖U i X‖ ≤ C)
    (hv : ∀ i, Square (v i)) (hw : ∀ i, Square (w i))
    (hV : ∀ i, RealWave (fun X ↦ conj (U i X) * G X) (v i))
    (hW : ∀ i, RealWave (fun X ↦ U i X * F X) (w i)) {s : ℝ} (hs : 0 < s) :
    2 * gaugeCurrent b.side ψ z v w ≤ shiftForm b.side (form b.side ψ) z z +
      s^2 * gaugeMass v + gaugeMass w := by
  let A := fun i X ↦ (s:ℂ)*U i X
  have hV' (i) : RealWave (fun X ↦ conj (A i X) * ((s:ℂ) * G X)) (s^2 • v i) := by
    convert (hV i).scale (s^2) using 1
    funext X
    simp only [A,map_mul,Complex.conj_ofReal,Complex.ofReal_pow]
    ring
  have hh := h.bottom.gauge h.1 (hz.scalar s) hF (hG.scale s)
    (U := A) (fun i ↦ bounded_scale (hu i) s) (fun i ↦ (hv i).scalar (s^2))
    (fun i ↦ (hw i).scalar s) hV' (fun i ↦ (hW i).mul_scale s)
  rw [gauge_current_scale,gauge_mass_scale,gauge_mass_scale,shiftForm_diag,
    h.2.2.1,mul_one,sub_self,zero_add,shiftForm_mul,shiftForm_swap _ _ (s • _),
    shiftForm_mul] at hh
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hs)).mp
  linarith only [hh]

theorem Ground.wronskian (h : Ground b ψ) (hz : Domain b.side z)
    (hF : RealWave F ψ) (hG : RealWave G z) (hu : ∀ i, ∃ C : ℝ, ∀ X, ‖U i X‖ ≤ C)
    (hv : ∀ i, Square (v i)) (hw : ∀ i, Square (w i))
    (hV : ∀ i, RealWave (fun X ↦ conj (U i X) * G X) (v i))
    (hW : ∀ i, RealWave (fun X ↦ U i X * F X) (w i)) :
    2 * gaugeCurrent b.side ψ z v w ≤ shiftForm b.side (form b.side ψ) z z + gaugeMass w := by
  have ht : Tendsto (fun s : ℝ ↦ shiftForm b.side (form b.side ψ) z z +
      s^2 * gaugeMass v + gaugeMass w) (𝓝[>] 0) (𝓝
        (shiftForm b.side (form b.side ψ) z z + gaugeMass w)) := by
    have he : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (((he.pow 2).mul_const (gaugeMass v)).const_add
      (shiftForm b.side (form b.side ψ) z z)).add_const (gaugeMass w)
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h.gauge_scale hz hF hG hu hv hw hV hW hs

theorem quadratic_cs {x a b : ℝ} (hb : 0 ≤ b) (h : ∀ t : ℝ, 2*t*x ≤ a + t^2*b) :
    x^2 ≤ a*b := by
  rcases hb.eq_or_lt with hz|hp
  · subst b
    by_cases hx : x = 0
    · simp [hx]
    have ht := h ((a+1)/(2*x))
    rw [mul_zero,add_zero] at ht
    have he : 2*((a+1)/(2*x))*x = a+1 := by field_simp
    linarith only [ht,he]
  have ht := h (x/b)
  field_simp at ht
  linarith only [ht]

theorem Ground.wronskian_cs (h : Ground b ψ) (hz : Domain b.side z)
    (hF : RealWave F ψ) (hG : RealWave G z) (hu : ∀ i, ∃ C : ℝ, ∀ X, ‖U i X‖ ≤ C)
    (hv : ∀ i, Square (v i)) (hw : ∀ i, Square (w i))
    (hV : ∀ i, RealWave (fun X ↦ conj (U i X) * G X) (v i))
    (hW : ∀ i, RealWave (fun X ↦ U i X * F X) (w i)) :
    gaugeCurrent b.side ψ z v w ^ 2 ≤
      shiftForm b.side (form b.side ψ) z z * gaugeMass w := by
  apply quadratic_cs (show 0 ≤ gaugeMass w from sum_nonneg fun _ _ ↦ mass_nonneg _)
  intro t
  have hv' (i) : RealWave (fun X ↦ conj ((t:ℂ)*U i X) * G X) (t • v i) := by
    simpa only [map_mul,Complex.conj_ofReal] using (hV i).mul_scale t
  have hh := h.wronskian hz hF hG (U := fun i X ↦ (t:ℂ)*U i X)
    (fun i ↦ bounded_scale (hu i) t) (fun i ↦ (hv i).scalar t)
    (fun i ↦ (hw i).scalar t) hv' (fun i ↦ (hW i).mul_scale t)
  simp only [gaugeCurrent,dot_mul,← mul_add,← mul_sum,gauge_mass_scale] at hh
  rw [mul_assoc]
  exact hh

end CoulombBEC
