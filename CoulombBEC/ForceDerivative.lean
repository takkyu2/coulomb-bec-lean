module

public import CoulombBEC.ForcePair

/-!
# Configuration derivatives of the force with the two resonant transfers removed
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {b : Box} {P : ℝ} {p : Wave} {ψ : Amp b.N}

def pairProbe (p : Wave) (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) :=
  probe (pairsOver N t) (pairFreq p) (fun z ↦ c z.2.2) f

theorem first_probe (p : Wave) (t : Finset Wave) (c : Wave → ℝ) (f : Amp N) (k : Fin N) :
    (∑ z ∈ pairsOver N t, (if z.1 = k then c z.2.2 else 0) • move (pairFreq p z) f) =
    move (-kick k p) (taggedField t c f k) := by
  rw [tagged_probe,pairsOver,sum_product,sum_eq_single_of_mem k (mem_univ k)]
  · ext x
    simp only [move,probe,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [pairFreq]
    congr 2
    abel
  intro i _ hi
  simp [hi]

theorem force_probe_derivative (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N)
    (k : Fin b.N) (a : Fin 3) :
    probe (pairsOver b.N (forceModes b P p)) (pairFreq p)
      (fun z ↦ forceCoeff b.side P p z.2.2 * component b.side (pairFreq p z) (k,a)) ψ =
    (2:ℝ) • move (-kick k p)
      (taggedField (forceModes b P p) (forceSlope b.side P p a) ψ k) := by
  let F (z : Trio b.N) := (if z.1 = k then forceSlope b.side P p a z.2.2 else 0) •
    move (pairFreq p z) ψ
  have he (z : Trio b.N) :
      (forceCoeff b.side P p z.2.2 * component b.side (pairFreq p z) (k,a)) • move (pairFreq p z) ψ =
        F z + F (reversePair p z) := by
    simp only [F,pairFreq_reverse]
    simp only [forceSlope,reversePair,forceCoeff_flip,pairFreq_component,
      show p - z.2.2 - p = -z.2.2 by abel]
    split_ifs <;> simp [mul_add,add_smul]
  unfold probe
  simp_rw [he]
  rw [sum_add_distrib,reverse_sum (p := p) (fun _ h ↦ forceModes_flip h) F,← two_smul ℝ]
  exact congrArg ((2:ℝ) • ·) (first_probe _ _ _ _ _)

theorem move_mass (u : Config N) (f : Amp N) : mass (move u f) = mass f := by
  rw [← dot_self,dot_move,sub_self,move_zero,dot_self]

def smoothRest (b : Box) (P : ℝ) (p : Wave) (ψ : Amp b.N) :=
  (1 / (2 * (b.N:ℝ))) • pairProbe p (forceModes b P p) (forceCoeff b.side P p) ψ

theorem Domain.smoothRest (h : Domain b.side ψ) (P : ℝ) (p : Wave) :
    Domain b.side (CoulombBEC.smoothRest b P p ψ) := (h.probe _ _ _).scalar _

theorem Ground.rest_form (h : Ground b ψ) (P : ℝ) (p : Wave) :
    shiftForm b.side (form b.side ψ) (smoothRest b P p ψ) (smoothRest b P p ψ) =
    (∑ a, fieldPower (forceModes b P p) (forceSlope b.side P p a) ψ) / (b.N:ℝ)^2 := by
  have hn := b.num_pos
  rw [smoothRest,shiftForm_mul,shiftForm_swap,shiftForm_mul,pairProbe,h.probe_form,
    Fintype.sum_prod_type,sum_comm]
  simp only [force_probe_derivative,mass_scale,move_mass,← mul_sum,fieldPower]
  field_simp

end CoulombBEC
