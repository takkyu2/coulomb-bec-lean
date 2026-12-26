module

public import CoulombBEC.TailFieldCost

/-!
# Sampling the derivative with resonant transfers removed
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N}

theorem tail_probe_derivative (b : Box) (R P : ℝ) (p : Wave) (ψ : Amp b.N)
    (k : Fin b.N) (a : Fin 3) :
    probe (pairsOver b.N (forceModes b P p)) (pairFreq p)
      (fun z ↦ finitePair b.side R P p z.2.2 * component b.side (pairFreq p z) (k,a)) ψ =
    (2:ℝ) • move (-kick k p)
      (taggedField (forceModes b P p) (finiteSlope b.side R P p a) ψ k) := by
  let F (z : Trio b.N) := (if z.1 = k then finiteSlope b.side R P p a z.2.2 else 0) •
    move (pairFreq p z) ψ
  have he (z : Trio b.N) :
      (finitePair b.side R P p z.2.2 * component b.side (pairFreq p z) (k,a)) • move (pairFreq p z) ψ =
        F z + F (reversePair p z) := by
    simp only [F,pairFreq_reverse]
    simp only [finiteSlope,reversePair,finitePair_flip,pairFreq_component,
      show p - z.2.2 - p = -z.2.2 by abel]
    split_ifs <;> simp [mul_add,add_smul]
  unfold probe
  simp_rw [he]
  rw [sum_add_distrib,reverse_sum (p := p) (fun _ h ↦ forceModes_flip h) F,← two_smul ℝ]
  exact congrArg ((2:ℝ) • ·) (first_probe _ _ _ _ _)

def finiteRest (b : Box) (R P : ℝ) (p : Wave) (ψ : Amp b.N) :=
  (1 / (2 * (b.N:ℝ))) • pairProbe p (forceModes b P p) (finitePair b.side R P p) ψ

theorem Domain.finiteRest (h : Domain b.side ψ) (R P : ℝ) (p : Wave) :
    Domain b.side (CoulombBEC.finiteRest b R P p ψ) := (h.probe _ _ _).scalar _

theorem Ground.finite_rest_form (h : Ground b ψ) (R P : ℝ) (p : Wave) :
    shiftForm b.side (form b.side ψ) (finiteRest b R P p ψ) (finiteRest b R P p ψ) =
    (∑ a, fieldPower (forceModes b P p) (finiteSlope b.side R P p a) ψ) / (b.N:ℝ)^2 := by
  have hn := b.num_pos
  rw [finiteRest,shiftForm_mul,shiftForm_swap,shiftForm_mul,pairProbe,h.probe_form,
    Fintype.sum_prod_type,sum_comm]
  simp only [tail_probe_derivative,mass_scale,move_mass,← mul_sum,fieldPower]
  field_simp

theorem Ground.finite_rest_bound (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    {R : ℝ} (hr : 0 < R) (P : ℝ) {p : Wave} (hp : p ≠ 0) :
    shiftForm b.side (form b.side ψ) (finiteRest b R P p ψ) (finiteRest b R P p ψ) ≤
    48 * slopeCostAt b.side R p * b.volume * electricCost 2 := by
  have hn := b.num_pos
  have hh (a : Fin 3) := h.electric_tail hl hd (slopeCostAt_pos b.side_pos R hp)
    (slope_decay b.side_pos hr P p a (forceModes b P p) (by simp [forceModes]))
  rw [h.finite_rest_form,div_le_iff₀ (by positivity : 0 < (b.N:ℝ)^2)]
  refine (sum_le_sum (s := univ) fun a _ ↦ hh a).trans_eq ?_
  simp [electricScale]
  ring

end CoulombBEC
