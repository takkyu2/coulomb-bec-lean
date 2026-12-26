module

public import CoulombBEC.Asymptotics
public import CoulombBEC.Phase

/-!
# The discrete lower bound on depletion in boxes of arbitrary size
-/

@[expose] public section
noncomputable section
open Filter Topology Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {f : State b.N} {P u : ℝ}

theorem ComplexGround.count_eq (hf : ComplexGround b f) (h : Ground b ψ) (p : Wave) :
    occupations f p = outside ψ p := by
  obtain ⟨a,c,hac,ha,hc⟩ := hf.coefficients h
  rw [occupations,ha,hc,outside_scale,outside_scale,← add_mul,hac,one_mul]

theorem boxSum_number (b : Box) : boxSum b.side ≤ numberConstant := by
  refine (boxSum_bound b.side_pos).2.trans ?_
  unfold numberConstant shellConstant
  linarith only [staticConstant_pos,variationConstant_pos,depletionConstant_pos]

theorem Ground.weighted_from_number (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^4 ≤ b.density) (hn : depleted b ψ ≤ numberConstant)
    (s : Finset Wave) :
    ∑ p ∈ s, energy b.side p * |outside ψ p - reference b.side p| ≤
      b.volume * kineticError P := by
  apply weighted_count h _ (static_scale h hl hP hd)
  refine (balance_rate h hl hP hd).trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add le_rfl ?_)
      (pow_pos (zero_lt_one.trans_le hP) _).le) b.vol_pos.le)
  exact mul_le_mul_of_nonneg_left hn (mul_pos (by norm_num) shellConstant_pos).le

def lossError (P u : ℝ) := shellConstant * u + kineticError P / u^2

theorem lossError_nonneg (hP : 1 ≤ P) (hu : 0 < u) : 0 ≤ lossError P u := by
  have := zero_lt_one.trans_le hP
  have := shellConstant_pos
  have := staticRate_pos
  have := staticConstant_pos
  have := variationConstant_pos
  unfold lossError kineticError balanceConstant numberConstant
  positivity

theorem Ground.loss_sum (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^4 ≤ b.density) (hn : depleted b ψ ≤ numberConstant)
    (hu : 0 < u) (s : Finset Wave) :
    ∑ p ∈ s, max 0 (reference b.side p - outside ψ p) ≤ b.volume * lossError P u := by
  let lo := s.filter fun p ↦ energy b.side p < u^2
  let hi := s.filter fun p ↦ ¬ energy b.side p < u^2
  have hs : (∑ p ∈ lo, max 0 (reference b.side p - outside ψ p)) ≤
      b.volume * (shellConstant*u) := by
    refine le_trans ?_ (reference_low b.side_pos hu lo fun p hp ↦ (mem_filter.mp hp).2)
    exact sum_le_sum fun p _ ↦ max_le (reference_nonneg _ _)
      (sub_le_self _ (outside_nonneg _ _))
  have ht : (∑ p ∈ hi, max 0 (reference b.side p - outside ψ p)) ≤
      b.volume * (kineticError P/u^2) := by
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hu),sum_mul]
    refine le_trans (sum_le_sum fun p hp ↦ ?_) (h.weighted_from_number hl hP hd hn hi)
    rw [mul_comm]
    refine mul_le_mul (le_of_not_gt (mem_filter.mp hp).2)
      (max_le (abs_nonneg _) ?_) (le_max_left _ _) (energy_nonneg _ _)
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [← sum_filter_add_sum_filter_not s (fun p ↦ energy b.side p < u^2),lossError,mul_add]
  exact add_le_add hs ht

theorem Ground.depletion_lower (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^4 ≤ b.density) (hu : 0 < u) :
    boxSum b.side - depleted b ψ ≤ lossError P u := by
  by_cases hn : depleted b ψ ≤ numberConstant
  · apply (mul_le_mul_iff_right₀ b.vol_pos).mp
    rw [mul_sub]
    refine le_of_tendsto ((reference_hasSum b.side_pos).sub h.depleted_sum)
      (Eventually.of_forall fun s ↦ ?_)
    exact (sum_le_sum fun p _ ↦ le_max_right _ _).trans (h.loss_sum hl hP hd hn hu s)
  exact (sub_nonpos.mpr ((boxSum_number b).trans (le_of_not_ge hn))).trans (lossError_nonneg hP hu)

theorem lower_all_boxes (hf : ComplexGround b f) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^4 ≤ b.density) (hu : 0 < u) :
    boxSum b.side - b.density * (1 - complexQ f) ≤
      shellConstant * u + kineticError P / u^2 := by
  obtain ⟨ψ,h⟩ := ground_exists b
  rw [hf.q_eq h]
  exact h.depletion_lower hl hP hd hu

theorem Ground.distance_upper (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : P^4 ≤ b.density) (hn : depleted b ψ ≤ numberConstant)
    (hu : 0 < u) :
    (∑' p, (1+energy b.side p) * |outside ψ p - reference b.side p|) / b.volume ≤
      depleted b ψ - boxSum b.side + 2 * lossError P u + kineticError P := by
  have ha := h.depleted_sum.sub (reference_hasSum b.side_pos)
  have ht := h.1.outside_kinetic.sub (kinetic_reference b.side_pos)
  have hg : HasSum (fun p ↦ (1+energy b.side p)*|outside ψ p - reference b.side p|)
      (∑' p, (1+energy b.side p)*|outside ψ p - reference b.side p|) := by
    apply Summable.hasSum
    refine (ha.summable.abs.add ht.summable.abs).congr fun p ↦ ?_
    simp only [← mul_sub,abs_mul,abs_of_nonneg (energy_nonneg _ _),add_mul,one_mul]
  rw [div_le_iff₀' b.vol_pos]
  have hh := hg.sub ha
  have hv : (∑' p, (1+energy b.side p)*|outside ψ p - reference b.side p|) -
      (b.volume * depleted b ψ - b.volume * boxSum b.side) ≤
      2 * (b.volume * lossError P u) + b.volume * kineticError P := by
    refine le_of_tendsto hh (Eventually.of_forall fun s ↦ ?_)
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (h.loss_sum hl hP hd hn hu s)
      zero_le_two) (h.weighted_from_number hl hP hd hn s))
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun p _ ↦ ?_
    rw [add_mul,one_mul]
    rcases le_total (outside ψ p) (reference b.side p) with he|he
    · rw [abs_of_nonpos (sub_nonpos.mpr he),max_eq_right (sub_nonneg.mpr he)]
      ring_nf
      exact le_rfl
    rw [abs_of_nonneg (sub_nonneg.mpr he),max_eq_left (sub_nonpos.mpr he)]
    ring_nf
    exact le_rfl
  linarith only [hv]

end CoulombBEC
