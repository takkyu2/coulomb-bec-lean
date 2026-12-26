module

public import CoulombBEC.HeatWindow
public import CoulombBEC.LabelBound

/-!
# A bound on the charge near a tagged particle, retaining the positive part of the heat comparison
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {s : Finset (Config N)} {ℓ : ℝ} {f : Amp N}

def charge (s : Finset (Config N)) (ℓ : ℝ) (k : Fin N) (f : Amp N) :=
  ∑ j, if k = j then 0 else pairMatrix s (shortHeat ℓ 1) k j f f

theorem OnCore.charge_measured (hf : OnCore s f) (hℓ : 0 < ℓ) (k : Fin N) :
    measuredInteraction s ℓ 1 k f + charge s ℓ k f / (4*N) ≤
    interaction (green ℓ) f f + mass f / 2 := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  rw [measuredInteraction,core_interaction hf hf]
  have he : mass f / 2 = (∑ i, ∑ j, twiceAffected i j k * mass f) / (4 * N : ℝ) := by
    simp only [← sum_mul,affected_sum]
    field_simp; ring
  have hv : charge s ℓ k f = ∑ i, ∑ j, if i = k then
      (if i = j then 0 else pairMatrix s (shortHeat ℓ 1) i j f f) else 0 := by
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · simp [charge]
    · intro i _ hi; simp [hi]
  rw [he,hv,← add_div,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  have ht : 0 ≤ twiceAffected i j k := by unfold twiceAffected; split_ifs <;> norm_num
  have hm := mul_nonneg ht (mass_nonneg f)
  by_cases hij : i = j
  · simpa only [ite_eq_left hij,ite_self,zero_add] using hm
  simp only [ite_eq_right hij]
  by_cases hi : i = k
  · rw [ite_eq_left hi,show smearing ℓ 1 i j k = smoothGreen ℓ 1 by ext; simp [smearing,hi]]
    have hu := (shortHeat_bounds hℓ s i j f).2
    rw [hf.heat_identity hij ℓ 1] at hu
    have ha : 1 ≤ twiceAffected i j k := by simp [twiceAffected,hi]; split <;> norm_num
    linarith [le_mul_of_one_le_left (mass_nonneg f) ha]
  rw [ite_eq_right hi,add_zero]
  by_cases hj : j = k
  · rw [show smearing ℓ 1 i j k = smoothGreen ℓ 1 by ext; simp [smearing,hj]]
    simpa [twiceAffected,hi,hj] using hf.pair_smear hij hℓ zero_le_one
  rw [show smearing ℓ 1 i j k = green ℓ by ext; simp [smearing,hi,hj]]
  exact le_add_of_nonneg_right hm

theorem Bottom.charge_core {b : Box} {E : ℝ} (h : Bottom b E) (hl : 1 ≤ b.side)
    {s : Finset (Config b.N)} {f : Amp b.N} (hf : OnCore s f) (k : Fin b.N) :
    charge s b.side k f ≤ (4*b.N) *
      (shiftForm b.side E f f + (packetCost + 1/2)*mass f) := by
  have hℓ := b.side_pos
  let g := measured b.side 1 k f
  obtain ⟨K,hk,hK⟩ := hf.trial_average hl k
  have hv := hf.interaction_sum hℓ one_pos k
  have hm := (hf.mass_average hℓ k).mul_left E
  have hu (c : Wave) : E * mass (g c) ≤ trialEnergy s b.side k f c +
      interaction (green b.side) (g c) (g c) := by
    have hg : OnCore s (g c) := hf.measured b.side 1 k c
    have hh := h.boost (hg.domain _) (kick k (recenter c))
    rw [tsum_eq_sum (s := s) (fun x hx ↦ by simp [hg x hx])] at hh
    exact hh
  have he := hm.summable.tsum_le_tsum hu (hk.add hv).summable
  rw [hm.tsum_eq,(hk.add hv).tsum_eq] at he
  have hz := partitionZ_pos hℓ one_pos
  have ha := mul_le_mul_of_nonneg_left (hf.charge_measured hℓ k) hz.le
  have hu' : 0 ≤ labelKinetic b.side k f :=
    tsum_nonneg fun x ↦ mul_nonneg (energy_nonneg _ _) (sq_nonneg _)
  rw [mul_comm (4*(b.N:ℝ)),← div_le_iff₀ (mul_pos (by norm_num) b.num_pos),
    shiftForm_diag,form]
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [he,hK,ha,mul_nonneg hz.le hu']

end CoulombBEC
