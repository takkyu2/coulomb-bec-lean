module

public import CoulombBEC.PacketInteraction
public import CoulombBEC.PacketWidth
public import CoulombBEC.Symmetries

/-!
# A variational operation removing the kinetic cost of one specified particle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {s : Finset (Config N)} {f : Amp N}

theorem Domain.label_kinetic (h : Domain ℓ f) (k : Fin N) :
    HasSum (fun x ↦ energy ℓ (x k) * f x ^ 2) (labelKinetic ℓ k f) := by
  have hs : Summable (fun x ↦ energy ℓ (x k) * f x ^ 2) := by
    apply h.2.of_nonneg_of_le
    · exact fun x ↦ mul_nonneg (energy_nonneg ℓ (x k)) (sq_nonneg (f x))
    · exact fun x ↦ mul_le_mul_of_nonneg_right (energy_le_free ℓ x k) (sq_nonneg (f x))
  exact hs.hasSum

theorem free_kick_sub (ℓ : ℝ) (k : Fin N) (x : Config N) (q : Wave) :
    free ℓ (x - kick k q) = free ℓ x - energy ℓ (x k) + energy ℓ (x k - q) := by
  rw [← sub_eq_iff_eq_add,free,free,← sum_erase_eq_sub (f := fun i ↦ energy ℓ (x i)) (mem_univ k)]
  rw [show energy ℓ (x k - q) = energy ℓ ((x - kick k q) k) by simp,
    ← sum_erase_eq_sub (f := fun i ↦ energy ℓ ((x - kick k q) i)) (mem_univ k)]
  exact sum_congr rfl fun i hi ↦ by simp [(mem_erase.mp hi).1]

theorem Bottom.boost {b : Box} {E : ℝ} (h : Bottom b E) {g : Amp b.N} (hg : Domain b.side g)
    (u : Config b.N) :
    E * mass g ≤ (∑' x, free b.side (x-u) * g x ^2) + interaction (green b.side) g g := by
  have hh := h _ (hg.move u)
  rw [form,interaction_move,sub_self,move_zero,
    ← dot_self, dot_move,sub_self,move_zero,dot_self] at hh
  have hk : kinetic b.side (move u g) = ∑' x, free b.side (x-u) * g x ^2 := by
    rw [kinetic,← (Equiv.subRight u).tsum_eq]
    simp [move]
  rwa [hk] at hh

def trialEnergy (s : Finset (Config N)) (ℓ : ℝ) (k : Fin N) (f : Amp N) (c : Wave) :=
  ∑ x ∈ s, free ℓ (x - kick k (recenter c)) * measured ℓ 1 k f c x ^ 2

theorem packet_energy (hℓ : 1 ≤ ℓ) (k : Fin N) (x : Config N) :
    ∃ A, HasSum (fun c ↦ free ℓ (x - kick k (recenter c)) * packet ℓ 1 (x k) c ^ 2) A ∧
      A ≤ partitionZ ℓ 1 * (free ℓ x - energy ℓ (x k) + packetCost) := by
  obtain ⟨C,hc,hu⟩ := recentered_width hℓ (x k)
  have hm := packet_mass (zero_lt_one.trans_le hℓ) one_pos (x k)
  simp only [free_kick_sub,add_mul]
  refine ⟨_,(hm.mul_left (free ℓ x - energy ℓ (x k))).add hc,?_⟩
  linarith

theorem OnCore.trial_average (hf : OnCore s f) (hℓ : 1 ≤ ℓ) (k : Fin N) :
    ∃ K, HasSum (trialEnergy s ℓ k f) K ∧ K ≤ partitionZ ℓ 1 *
      (kinetic ℓ f - labelKinetic ℓ k f + packetCost * mass f) := by
  choose A ha hu using packet_energy hℓ k
  have he : labelKinetic ℓ k f = ∑ x ∈ s, energy ℓ (x k) * f x ^ 2 :=
    tsum_eq_sum fun x hx ↦ by simp [hf x hx]
  refine ⟨∑ x ∈ s, A x * f x ^ 2,?_,?_⟩
  · unfold trialEnergy
    simp only [CoulombBEC.measured,mul_pow,← mul_assoc]
    exact hasSum_sum fun x _ ↦ (ha x).mul_right _
  · rw [hf.kinetic_eq,he,hf.mass_eq,mul_sum,← sum_sub_distrib,← sum_add_distrib,mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    exact (mul_le_mul_of_nonneg_right (hu x) (sq_nonneg _)).trans_eq (by ring)

theorem OnCore.mass_average (hf : OnCore s f) (hℓ : 0 < ℓ) (k : Fin N) :
    HasSum (fun c ↦ mass (CoulombBEC.measured ℓ 1 k f c)) (partitionZ ℓ 1 * mass f) := by
  simp only [fun c ↦ (hf.measured ℓ 1 k c).mass_eq, hf.mass_eq,
    CoulombBEC.measured,mul_pow,mul_sum]
  exact hasSum_sum fun x _ ↦ (packet_mass hℓ one_pos (x k)).mul_right _

end CoulombBEC
