module

public import CoulombBEC.CosineShift

/-!
# A volume-uniform estimate for modulation of a sampled field
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {t : Finset Wave}
    {c : Wave → ℝ} {P R δ : ℝ}

def modulationCost (t : Finset Wave) (c : Wave → ℝ) (f : Amp b.N) (r : Site) :=
  ∑ i, mass (cosineShift r i (taggedField t c f i) - taggedField t (cosinePart r c) f i)

def modulationRate (P R d A δ : ℝ) :=
  2 * (movingRate P R d A δ + diagonalBound P ^ 2 / d)

theorem Ground.modulation_bound (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (hR : 0 < R) (hδ : 0 < δ) (r : Site) :
    (b.N:ℝ)⁻¹^2 * modulationCost (b := b) t c ψ r ≤ 2*δ * translationCost F r +
      b.volume * modulationRate P R b.density (chargeError b ψ) δ := by
  have hh := sum_le_sum (s := univ) fun i _ ↦ hF.mismatch_mass h.1 t c i r
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    h.2.2.1,mul_one] at hh
  have hv := h.moving_field hF hl hd ht hP hz hc hR hδ r
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (diagonal_bound ht hP hz hc r) 2) b.num_pos.le
  refine (mul_le_mul_of_nonneg_left
    (hh.trans (mul_le_mul_of_nonneg_left (add_le_add hv he) zero_le_two))
    (sq_nonneg (b.N:ℝ)⁻¹)).trans_eq ?_
  have := b.num_pos
  have := b.vol_pos
  rw [modulationRate,Box.density]
  field_simp
  ring

theorem modulation_point (x y z α n : ℝ) (ha : |α| ≤ 1) :
    (α*x-n*z)^2 ≤ 2 * ((x-n*y)^2 + n^2*(α*y-z)^2) := by
  have he : α*x-n*z = α*(x-n*y)+n*(α*y-z) := by ring
  rw [he]
  refine (sq_sum_bound _ _).trans ?_
  rw [mul_pow,mul_pow]
  have hs : α^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) ha 2
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left (sq_nonneg _) hs) le_rfl) zero_le_two

theorem modulation_mass {N : ℕ} {ℓ : ℝ} {f g w : Amp N}
    (hf : Domain ℓ f) (hg : Domain ℓ g) (hw : Domain ℓ w) (r : Site) (i : Fin N) (n : ℝ) :
    mass (cosineShift r i f - n • w) ≤
      2 * (mass (f - n • g) + n^2 * mass (cosineShift r i g - w)) := by
  refine hasSum_le (fun x ↦ ?_) ((hf.cosine r i).sub (hw.scalar n)).1.hasSum
    ((((hf.sub (hg.scalar n)).1.hasSum).add (((hg.cosine r i).sub hw).1.hasSum.mul_left
      (n^2))).mul_left 2)
  exact modulation_point _ _ _ _ _ ((Complex.abs_re_le_norm _).trans_eq (wave_norm _ _))

end CoulombBEC
