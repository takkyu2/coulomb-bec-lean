module

public import CoulombBEC.JointCharge
public import CoulombBEC.SuperpositionLimit

/-!
# Joint charge on the full Coulomb form domain and a weighted synthesis estimate
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N} {b : Box} {E : ℝ}

def sampledCharge (ℓ : ℝ) (i : Fin N) (f : Amp N) :=
  ∑ j, if i = j then 0 else
    ∑' p, shortHeat ℓ 1 p * corr f f (transfer i j p)

theorem sampledCharge_limit (hℓ : 0 < ℓ) (hf : Domain ℓ f) (i : Fin N) :
    Tendsto (fun n : ℕ ↦ charge (free_sublevel_finite hℓ n).toFinset ℓ i (testCut ℓ n f))
      atTop (𝓝 (sampledCharge ℓ i f)) := by
  unfold charge sampledCharge
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  simp only [ite_eq_right hij,← fun n ↦ (pair_matrix_sum
    (testCut_core hℓ f n) (testCut_core hℓ f n) hij (shortHeat ℓ 1)).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    ((short_sum hℓ).abs.mul_right (mass (fun x ↦ |f x|)))
    (fun p ↦ (core_corr hf hf (transfer i j p)).const_mul _) (Eventually.of_forall fun n p ↦ ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left ((core_corr_bound hℓ hf hf n _).trans
    ((le_abs_self _).trans (corr_bound hf.abs _))) (abs_nonneg _)

theorem Bottom.charges (h : Bottom b E) (hl : 1 ≤ b.side) {g : Amp b.N} (hg : Domain b.side g)
    (I : Finset (Fin b.N)) :
    ∑ i ∈ I, sampledCharge b.side i g ≤ 8*b.N *
      (shiftForm b.side E g g + I.card * (packetCost + 1/2) * mass g) := by
  rw [shiftForm_diag]
  have hm := core_mass hg
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun i _ ↦
    sampledCharge_limit b.side_pos hg i)
    ((((core_form_limit b.side_pos hg).sub (hm.const_mul E)).add (hm.const_mul _)).const_mul _)
      (fun n ↦ ?_)
  simpa only [shiftForm_diag] using h.charge_joint hl I (testCut_core b.side_pos g n)

theorem charge_synthesis (hℓ : 0 < ℓ) {v : Fin N → Amp N}
    (hv : ∀ i, Domain ℓ (v i)) (t : Finset Wave) :
    ∑ p ∈ t, profileW ℓ p * mass (synth v p) ≤
      4 * ((∑ i, sampledCharge ℓ i (v i)) +
        (∑' p, shortHeat ℓ 1 p) * ∑ i, mass (v i)) := by
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun p _ ↦
    (synth_cut hv hℓ p).const_mul _) (((tendsto_finsetSum _ fun i _ ↦
      sampledCharge_limit hℓ (hv i) i).add ((tendsto_finsetSum _ fun i _ ↦
        core_mass (hv i)).const_mul _)).const_mul _) fun n ↦ ?_
  obtain ⟨C,hc,hu⟩ := synth_core (fun i ↦ testCut_core hℓ (v i) n) hℓ
  have hs := (hc.summable.sum_le_tsum t fun p _ ↦ mul_nonneg
    ((div_nonneg (profileW_pos _ _).le (by norm_num : (0:ℝ) ≤ 4)).trans
      (shortHeat_comp hℓ p).1) (mass_nonneg _)).trans_eq hc.tsum_eq
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.trans hu) (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun p _ ↦ ?_
  rw [← mul_assoc,mul_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mp
    (shortHeat_comp hℓ p).1) (mass_nonneg _)

end CoulombBEC
