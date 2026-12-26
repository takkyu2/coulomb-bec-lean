module

public import CoulombBEC.FieldBound
public import CoulombBEC.Bootstrap

/-!
# Box-independent control of the fluctuating Coulomb field at the particles
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N} {P : ℝ} {c : Wave → ℝ} {t : Finset Wave}

theorem potentialCut_pos (hP : 0 < P) : 0 < potentialCut P := by
  have := shellConstant_pos
  have := staticConstant_pos
  unfold potentialCut
  positivity

theorem underRadius.coulomb {ℓ : ℝ} (ht : underRadius ℓ P t) (hℓ : 0 < ℓ) (hP : 0 < P) :
    ∑ p ∈ t, green ℓ p ≤ ℓ^3 * shellConstant * (P+1) :=
  coulomb_low hℓ (by positivity : 0 < P+1) t fun p hp ↦
    (ht p hp).trans_lt (by nlinarith)

theorem Ground.coulomb_density (h : Ground b ψ) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) :
    ∑ p ∈ t, green b.side p * mass (densityMode p ψ) ≤
    (b.N:ℝ) * (b.volume * potentialCut P) := by
  have hi := (coulomb_identity b.side_pos h.1 b.num_pos h.2.2.1).1
  have hu := hi.sum_le_tsum t (fun _ _ ↦ abs_nonneg _)
  rw [deviation_sum] at hu
  have hr := (ht.coulomb b.side_pos hP)
  have hv := hu.trans (mul_le_mul_of_nonneg_left (deviation_bound h hd) b.vol_pos.le)
  have ha (p : Wave) :
      green b.side p * mass (densityMode p ψ) ≤
      (b.N:ℝ) * (green b.side p + |(structureFactor p ψ - 1) / energy b.side p|) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_abs_self _)) b.num_pos.le)
    rw [green,← add_div,show 1+(structureFactor p ψ - 1) = structureFactor p ψ by ring,structureFactor]
    have hn := b.num_pos
    rw [← mul_div_assoc,mul_div_cancel₀ _ hn.ne',one_div,inv_mul_eq_div]
  refine (sum_le_sum (s := t) (fun p _ ↦ ha p)).trans ?_
  rw [← mul_sum,sum_add_distrib,potentialCut,mul_add b.volume,
    ← mul_assoc b.volume shellConstant]
  exact mul_le_mul_of_nonneg_left (add_le_add hr hv) b.num_pos.le

theorem Ground.electric_load (h : Ground b ψ) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P)
    (hc : ∀ p ∈ t, c p^2 ≤ green b.side p) :
    sampleLoad b.side t (modeField c ψ) ≤
      (1+P^2)^2 * ((b.N:ℝ)*(b.volume * potentialCut P)) := by
  rw [modeField_cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.coulomb_density hd ht hP) (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have := energy_nonneg b.side p
  rw [profileW,weight,div_pow,one_pow,one_div,div_inv_eq_mul,mul_comm (c p ^ 2 * _)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (ht p hp)) _)
    (mul_le_mul_of_nonneg_right (hc p hp) (mass_nonneg _))
    (mul_nonneg (sq_nonneg _) (mass_nonneg _)) (sq_nonneg _)

theorem Ground.electric (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (ht : underRadius b.side P t) (hP : 0 < P) (hc : ∀ p ∈ t, c p^2 ≤ green b.side p) :
    fieldPower t c ψ ≤ (b.N:ℝ)^2 * b.volume * electricCost P := by
  have hm : ∑ p ∈ t, c p ^ 2 ≤ b.volume * potentialCut P := by
    refine ((sum_le_sum hc).trans (ht.coulomb b.side_pos hP)).trans ?_
    rw [potentialCut,mul_add b.volume,← mul_assoc b.volume shellConstant]
    exact le_add_of_nonneg_right (mul_nonneg b.vol_pos.le staticConstant_pos.le)
  refine (h.field_bound hl hd ht hP c).trans ((add_le_add
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (pairConstant_pos P).le (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left (h.electric_load hd ht hP hc)
      (mul_nonneg (by positivity) (fieldRate_pos P).le))).trans_eq ?_)
  unfold electricCost
  ring

end CoulombBEC
