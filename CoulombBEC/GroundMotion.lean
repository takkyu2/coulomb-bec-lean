module

public import CoulombBEC.SmallStepFit
public import CoulombBEC.DriftScale

/-!
# Fitting every infinitesimal coordinate shift from saturation of the drift cost
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {δ P R : ℝ}

theorem clipped_light (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hP : 0 < P) (hR : 0 < R)
    (hδ : 0 < δ) (hu : δ ≤ 1)
    (ht : tailRate P R b.density (chargeError b ψ) ≤ (δ/2)^2 * δ^2)
    {t : Finset Wave} {c : Wave → ℝ} (ha : underRadius b.side P t)
    (hz : 0 ∉ t) (hc : ∀ q ∈ t, c q ^ 2 ≤ green b.side q) :
    len b (times b (raw b t c) F - times b (light b t c δ) F) ≤ δ/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  apply (clipping_length hF hδ hu (light_control ha hP hz hc hδ)).trans
  rw [div_le_iff₀ b.vol_pos,div_le_iff₀ (sq_pos_of_pos hδ),div_le_iff₀ (sq_pos_of_pos b.num_pos)]
  exact (h.field_tails hF hl hd ha hP hz hc hR).trans
    ((mul_le_mul_of_nonneg_left ht (mul_nonneg (sq_nonneg _) b.vol_pos.le)).trans_eq (by ring))

theorem ground_motion (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : driftScale P ^ 4 ≤ b.density) (hR : 0 < R)
    (hδ : 0 < δ) (hu : δ ≤ 1) (hg : (shellConstant + 5/2) / P^3 < (δ/2)^2)
    (ht : tailRate P R b.density (chargeError b ψ) ≤ (δ/2)^2 * δ^2) :
    Infinitesimal b F δ (4 * diagonalBound P) := by
  intro a
  let t := activeModes b P
  let c := waveD b.side a (screening b.side)
  have hp := zero_lt_one.trans_le hP
  have ha : underRadius b.side P t := active_radius b P
  have hz : 0 ∉ t := by simp [t]
  have hc (q) (hq : q ∈ t) : c q ^ 2 ≤ green b.side q :=
    drift_screened b.side_pos ((active_mem b P q).mp hq).1 a
  have he := clipped_light h hF hl (scale_hd (driftScale_one hP) hd) hp hR hδ hu ht ha hz hc
  have hw := light_control ha hp hz hc hδ
  have hk := (div_lt_iff₀' b.vol_pos).mp ((h.gradient_rate hl hP hd).trans_lt hg)
  unfold gradientCost at hk
  have hb := lt_of_le_of_lt (single_le_sum (f:=fun a ↦ ∑ i,
    mass (momentum b.side (i,a) ψ - (b.N:ℝ)⁻¹ •
      taggedField t (waveD b.side a (screening b.side)) ψ i))
    (fun _ _ ↦ sum_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)) (mem_univ a)) hk
  filter_upwards [short_raw hF h.1 hδ (t:=t) (c:=c) a hb,self_mem_nhdsWithin] with x hx hp'
  exact fit_step hF.lp (valid_raw hF t c) hw he hp' hx

end Walk

end CoulombBEC
