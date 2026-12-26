module

public import CoulombBEC.HighSynthesis
public import CoulombBEC.TraceDual

/-!
# Removing the cutoff weight on its own bandwidth, then dualizing
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {P E : ℝ} {t : Finset Wave}

theorem Bottom.broad_partial (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density) (hP : 1 ≤ P)
    {v : Fin b.N → Amp b.N} (hv : ∀ i, Domain b.side (v i)) (t : Finset Wave) :
    (∑ p ∈ t, profileW (P*b.side) p * mass (synth v p)) ≤ 16 * b.N * P^2 *
      ∑ i, (shiftForm b.side E (v i) (v i) + (P^2 * fieldConstant) * mass (v i)) := by
  have hh (n : ℕ) := h.broad_core hl hd hP (fun i ↦ testCut_core b.side_pos (v i) n) t
  simp only [shiftForm_diag] at hh ⊢
  exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun p _ ↦
    (synth_cut hv b.side_pos p).const_mul _) ((tendsto_finsetSum _ fun i _ ↦
      ((core_form_limit b.side_pos (hv i)).sub ((core_mass (hv i)).const_mul E)).add
        ((core_mass (hv i)).const_mul (P^2 * fieldConstant))).const_mul _) hh

theorem Bottom.unweighted (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hP : 1 ≤ P) (ht : underRadius b.side P t)
    {v : Fin b.N → Amp b.N} (hv : ∀ i, Domain b.side (v i)) :
    (∑ p ∈ t, mass (synth v p)) ≤ 64 * b.N * P^2 *
      ∑ i, (shiftForm b.side E (v i) (v i) + (P^2 * fieldConstant) * mass (v i)) := by
  have hp := zero_lt_one.trans_le hP
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (h.broad_partial hl hd hP hv t)
    (show (0:ℝ) ≤ 4 by norm_num)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun p hq ↦ ?_
  have he := energy_nonneg b.side p
  have hu := (div_le_one (by positivity : 0 < P^2)).mpr (ht p hq)
  have ha : 1 ≤ 4*profileW (P*b.side) p := by
    rw [profileW,weight,energy_rescale _ hp,div_pow,one_pow,← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    nlinarith [div_nonneg he (sq_nonneg P)]
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (mass_nonneg _) ha

theorem Bottom.broad_dual (h : Bottom b E) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hP : 1 ≤ P) (ht : underRadius b.side P t) {u : Wave → Amp b.N} {v : Fin b.N → Amp b.N}
    (hu : ∀ p ∈ t, Domain b.side (u p)) (hv : ∀ i, Domain b.side (v i)) (r : ℝ) :
    2 * r * (∑ i, dot (v i) (onSites t u i)) ≤
    (∑ i, (shiftForm b.side E (v i) (v i) + (P^2 * fieldConstant) * mass (v i))) +
      64 * b.N * P^2 * r^2 * ∑ p ∈ t,mass (u p) := by
  have hn := b.num_pos
  have hp := zero_lt_one.trans_le hP
  have hz := sum_le_sum (s:=t) fun p hq ↦ weighted_dot_young (hu p hq) (synth_domain hv p)
    zero_lt_one (64*b.N*P^2*r)
  simp only [one_mul,div_one,← mul_sum,sum_add_distrib] at hz
  have hx := h.unweighted hl hd hP ht hv
  rw [sample_adjoint hu hv]
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 64*b.N*P^2)).mp
  linarith only [hz,hx]

end CoulombBEC
