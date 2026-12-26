module

public import CoulombBEC.CosineBound
public import CoulombBEC.DriftScale

/-!
# Approximation of modulated momentum on a fixed band
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {t : Finset Wave}
    {c : Wave → ℝ} {P R δ : ℝ}

def modulatedCost (b : Box) (t : Finset Wave) (c : Wave → ℝ) (ψ : Amp b.N) (r : Site) :=
  ∑ a, ∑ i, mass (cosineShift r i (momentum b.side (i,a) ψ) -
    (b.N:ℝ)⁻¹ • taggedField t (waveD b.side a (cosinePart r c)) ψ i)

theorem cosine_diff (ℓ : ℝ) (a : Fin 3) (r : Site) (c : Wave → ℝ) :
    waveD ℓ a (cosinePart r c) = cosinePart r (waveD ℓ a c) := by
  ext p
  unfold waveD cosinePart
  ring

theorem Ground.cosine_cost (h : Ground b ψ) (t : Finset Wave) (c : Wave → ℝ) (r : Site) :
    modulatedCost b t c ψ r ≤ 2 * (gradientCost b t c ψ +
      ∑ a, (b.N:ℝ)⁻¹^2 * modulationCost (b := b) t (waveD b.side a c) ψ r) := by
  unfold gradientCost modulatedCost
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun a _ ↦ ?_
  rw [cosine_diff,modulationCost,mul_sum,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ ↦ modulation_mass (h.eigen.regular.momentum (i,a))
    (h.1.tagged t (waveD b.side a c) i) (h.1.tagged t _ i) r i (b.N:ℝ)⁻¹

theorem Ground.modulated_bound (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hR : 0 < R) (hδ : 0 < δ) (r : Site) :
    modulatedCost b t (screening b.side) ψ r ≤
    2 * gradientCost b t (screening b.side) ψ + 12*δ * translationCost F r +
      6 * b.volume * modulationRate P R b.density (chargeError b ψ) δ := by
  have hm (a : Fin 3) := h.modulation_bound hF hl hd ht hP hz
    (c := waveD b.side a (screening b.side))
    (fun p hp ↦ drift_screened b.side_pos (ne_of_mem_of_not_mem hp hz) a) hR hδ r
  refine (h.cosine_cost t (screening b.side) r).trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sum_le_sum fun a _ ↦ hm a)) zero_le_two).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end CoulombBEC
