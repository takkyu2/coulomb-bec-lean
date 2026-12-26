module

public import CoulombBEC.TailFieldCost
public import CoulombBEC.RegularSpectrum

/-!
# The potential bracket of the finite long-range force
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ z : Amp b.N} {S : Set (Amp b.N)} {p : Wave} {R : ℝ}

def finiteBracket (b : Box) (R P : ℝ) (p : Wave) (f g : Amp b.N) :=
  (∑ i, stressTrace b.side p (waveBall b P) (finiteProj b.side R P p) f g i) / (2*b.N)

theorem finite_bracket (hψ : Regular b.side ψ) (hz : Regular b.side z)
    (R P : ℝ) (p : Wave) :
    (∑' q, finiteFactor b.side R P q * transferBracket b p ψ z q) =
    finiteBracket b R P p ψ z := by
  rw [tsum_eq_sum (s := waveBall b P) (fun q hq ↦ by
    rw [waveBall_mem] at hq
    rw [finiteFactor,ite_eq_right hq,zero_mul])]
  let F (q : Wave) := finiteProj b.side R P p q * fluxModes b.side p ψ z q
  have he (q : Wave) : finiteFactor b.side R P q * transferBracket b p ψ z q =
      (F q + F (-q)) / (4*b.N) := by
    unfold F
    rw [transferBracket,pair_commutator hψ hz,finiteProj_neg,finiteProj,projectionK,green]
    ring
  rw [finiteBracket,stressTrace_sum hψ hz]
  simp only [he,← sum_div,sum_add_distrib,sum_flip_ball]
  unfold F
  ring

theorem Family.finite_super (hs : Family b S) (hf : Regular b.side ψ)
    (s : Finset S) (c : S → ℝ) (p : Wave) (R P : ℝ) :
    finiteBracket b R P p ψ (superpose s c) = ∑ a ∈ s, c a * finiteBracket b R P p ψ a.val := by
  simp only [finiteBracket,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm (s := s)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [stressTrace,mul_add,sum_add_distrib]
  rw [hs.long_super s c i p (hf.domain.tagged _ _ _).square,
    hs.moved_super s c _ (((hf.parallel i p).tagged _ _ _).square)]

theorem finiteBracket_bound (h : Ground b ψ) (hz : Domain b.side z)
    (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (hr : 0 < R) (P : ℝ) :
    finiteBracket b R P p ψ z ^ 2 ≤ shiftForm b.side (form b.side ψ) z z *
      (4 * energy b.side p ^ 2 * smoothSize R * b.volume * electricCost 2) := by
  have hn := b.num_pos
  have ht := energy_pos b.side_pos hp
  have hc := h.electric_tail hl hd (mul_pos ht (smoothSize_pos R))
    (proj_decay b.side_pos hr P p (waveBall b P))
  rw [finiteBracket,div_pow,div_le_iff₀ (by positivity)]
  refine (stressTrace_bound h hz p _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left hc (mul_nonneg ht.le (h.bottom.nonneg hz))).trans_eq ?_
  unfold electricScale
  ring

end CoulombBEC
