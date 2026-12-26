module

public import CoulombBEC.BlockCommutator

/-!
# Finite weighted stress transfers as traces at particle positions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem dot_trace (hf : Domain ℓ f) (hg : Domain ℓ g) (s : Finset Wave)
    (c : Wave → ℝ) (i : Fin N) :
    dot g (taggedField s c f i) =
      ∑ q ∈ s, c q * ∑ j, dot g (move (transfer i j q) f) := by
  rw [taggedField_pair]
  simp only [pairField]
  rw [dot_sum _ hg (fun j _ ↦ hf.probe s (transfer i j) c)]
  simp only [probe,dot_sum _ hg (fun _ _ ↦ (hf.move _).scalar _),dot_mul,mul_sum]
  rw [sum_comm]

def stressTrace (ℓ : ℝ) (p : Wave) (s : Finset Wave) (c : Wave → ℝ)
    (f g : Amp N) (i : Fin N) :=
  dot (move (kick i p) (longitudinal ℓ i p g)) (taggedField s c f i) +
    dot (move (kick i p) g) (taggedField s c (longitudinal ℓ i p f) i)

theorem stressTrace_sum (hf : Regular ℓ f) (hg : Regular ℓ g)
    (p : Wave) (s : Finset Wave) (c : Wave → ℝ) :
    ∑ i, stressTrace ℓ p s c f g i = ∑ q ∈ s, c q * fluxModes ℓ p f g q := by
  simp only [stressTrace,dot_trace hf.domain ((hg.parallel _ _).move _),
    dot_trace (hf.parallel _ _) (hg.domain.move _),← sum_add_distrib,← mul_add]
  rw [sum_comm]
  simp only [fluxModes,stressFlux,mul_sum]

def regularBracket (b : Box) (P : ℝ) (p : Wave) (f g : Amp b.N) :=
  (∑ i, stressTrace b.side p (waveBall b P) (projected b.side P p) f g i) / (2*b.N)

variable {b : Box} {ψ z : Amp b.N} {P : ℝ}

def transferBracket (b : Box) (p : Wave) (ψ z : Amp b.N) (q : Wave) :=
  green b.side q * (pairs z (stressOperator b.side p ψ) q -
    pairs ψ (stressOperator b.side (-p) z) q) / (4 * b.N)

theorem transferBracket_sum (hψ : Regular b.side ψ) (hz : Regular b.side z) (p : Wave) :
    HasSum (transferBracket b p ψ z) (potentialBracket b p ψ z) := by
  have hx := Summable.of_abs (regular_summable hz (hψ.stress_sq p))
  have hy := Summable.of_abs (regular_summable hψ (hz.stress_sq (-p)))
  unfold transferBracket
  simp only [potentialBracket,interaction,← sub_div,mul_sub]
  exact (hx.hasSum.sub hy.hasSum).div_const _

theorem tapered_bracket (hψ : Regular b.side ψ) (hz : Regular b.side z)
    (hP : 0 < P) (p : Wave) :
    (∑' q, forceTaper b.side P q * transferBracket b p ψ z q) =
    regularBracket b P p ψ z := by
  rw [tsum_eq_sum (s := waveBall b P) (fun q hq ↦ by
    rw [waveBall_mem] at hq
    rw [forceTaper_support hP (le_of_not_ge hq),zero_mul])]
  let F (q : Wave) := projected b.side P p q * fluxModes b.side p ψ z q
  have he (q : Wave) : forceTaper b.side P q * transferBracket b p ψ z q =
      (F q + F (-q)) / (4*b.N) := by
    unfold F
    rw [transferBracket,pair_commutator hψ hz,projected_neg,projected,projectionK,green]
    ring
  rw [regularBracket,stressTrace_sum hψ hz]
  simp only [he,← sum_div,sum_add_distrib,sum_flip_ball]
  unfold F
  ring

theorem regularBracket_limit (hψ : Regular b.side ψ) (hz : Regular b.side z) (p : Wave) :
    Tendsto (fun P ↦ regularBracket b P p ψ z) atTop (𝓝 (potentialBracket b p ψ z)) := by
  have hh := transferBracket_sum hψ hz p
  let A := transferBracket b p ψ z
  have ht : Tendsto (fun P ↦ ∑' q, forceTaper b.side P q * A q) atTop (𝓝 (∑' q, A q)) := by
    refine tendsto_tsum_of_dominated_convergence hh.summable.norm (fun q ↦ ?_)
      (Eventually.of_forall fun P q ↦ ?_)
    · simpa only [one_mul] using (taper_limit b.side q).mul_const (A q)
    · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (forceTaper_bounds _ _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (forceTaper_bounds _ _ _).2
  rw [show (∑' q, A q) = potentialBracket b p ψ z from hh.tsum_eq] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun _ hP ↦ tapered_bracket hψ hz hP p)

end CoulombBEC
