module

public import CoulombBEC.TailShift

/-!
# The exceptional-field estimate holds with an arbitrary displacement of the sampled particle
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {t : Finset Wave}
    {c : Wave → ℝ} {P R : ℝ}

def shiftedExceptional (b : Box) (t : Finset Wave) (c : Wave → ℝ) (F : FieldFn b.N)
    (r : Site) := ∑ i, expect F (fun X ↦ exceptional b.N (fieldValue t c i (X+place i r)))

theorem shifted_exceptional (hF : RealWave F ψ) (hm : mass ψ = 1)
    (t : Finset Wave) (c : Wave → ℝ) (r : Site) :
    shiftedExceptional b t c F r ≤ 81 * (exceptionalLoad b t (cosinePart r c) F +
      exceptionalLoad b t (sinePart r c) F + b.N * ‖diagonalShift t c r‖^2) := by
  have he : (b.N:ℝ) * ‖diagonalShift t c r‖^2 =
      ∑ _i : Fin b.N, ‖diagonalShift t c r‖^2 := by simp
  rw [shiftedExceptional,exceptionalLoad,exceptionalLoad,he,← sum_add_distrib,
    ← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hv := exceptional_cont b.num_pos (fieldValue_cont t (cosinePart r c) i)
  have hw := exceptional_cont b.num_pos (fieldValue_cont t (sinePart r c) i)
  have hx : Continuous (fun X ↦ exceptional b.N (fieldValue t c i (X+place i r))) :=
    exceptional_cont b.num_pos ((fieldValue_cont t c i).comp (continuous_id'.add continuous_const))
  have hh : ‖diagonalShift t c r‖^2 = expect F (fun _ ↦ ‖diagonalShift t c r‖^2) := by
    rw [expect_const,hF.mass_eq,hm,mul_one]
  rw [hh,← expect_add hF.lp hv hw,← expect_add hF.lp (show Continuous (fun X ↦
    exceptional b.N (fieldValue t (cosinePart r c) i X) +
      exceptional b.N (fieldValue t (sinePart r c) i X)) from hv.add hw) continuous_const,
      ← expect_scale]
  refine expect_mono hF.lp hx (continuous_const.mul ((hv.add hw).add continuous_const))
    fun X ↦ ?_
  rw [field_shift]
  exact exceptional_sum b.num_pos _ _ _

def shiftedRate (P R d A : ℝ) :=
  81 * (tailRate P R d A + tailRate P R d A + diagonalBound P ^ 2 / d)

theorem Ground.shifted_tails (h : Ground b ψ) (hF : RealWave F ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (ht : underRadius b.side P t) (hP : 0 < P) (hz : 0 ∉ t)
    (hc : ∀ q ∈ t, c q^2 ≤ green b.side q) (hR : 0 < R) (r : Site) :
    shiftedExceptional b t c F r ≤ (b.N:ℝ)^2 * b.volume *
      shiftedRate P R b.density (chargeError b ψ) := by
  have ha := h.field_tails hF hl hd ht hP hz (c := cosinePart r c) (fun q hq ↦
    (le_add_of_nonneg_right (sq_nonneg (sinePart r c q))).trans
      ((shifted_coeff r c q).trans_le (hc q hq))) hR
  have hb := h.field_tails hF hl hd ht hP hz (c := sinePart r c) (fun q hq ↦
    (le_add_of_nonneg_left (sq_nonneg (cosinePart r c q))).trans
      ((shifted_coeff r c q).trans_le (hc q hq))) hR
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (diagonal_bound ht hP hz hc r) 2) b.num_pos.le
  refine (shifted_exceptional hF h.2.2.1 t c r).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ha hb) he) (by norm_num : (0:ℝ) ≤ 81)).trans_eq ?_)
  have := b.num_pos
  have := b.vol_pos
  rw [shiftedRate,Box.density]
  field_simp

end CoulombBEC
