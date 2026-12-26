module

public import CoulombBEC.Exchange
public import CoulombBEC.Point

/-!
# Variational estimate in terms of finite-support amplitudes
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

namespace Band

variable {b : Box} {ψ : Amp b.N} {p : Wave}

def fee (B : Band) (ℓ : ℝ) (p : Wave) :=
  energy ℓ p * B.mean p + green ℓ p / 2 * ((1 - B.z p) * B.mean p - B.z p)

def interactionCost (B : Band) (ℓ : ℝ) := ∑ p ∈ B.modes, green ℓ p * B.z p

def remainder (B : Band) (ℓ : ℝ) := ∑' p, green ℓ p * B.quartic p

theorem quartic_sum (B : Band) (ℓ : ℝ) : Summable (fun p ↦ green ℓ p * B.quartic p) := by
  simp only [quartic, mul_sum]
  refine summable_sum fun q _ ↦ ?_
  refine summable_of_ne_finset_zero (s := B.modes.image (fun r ↦ r - q)) fun p hp ↦ ?_
  have h : q + p ∉ B.modes :=
    fun h ↦ hp (mem_image.mpr ⟨q+p, h, by abel⟩)
  simp [B.anomalous_off h]

theorem fee_sum (B : Band) (ℓ : ℝ) :
    HasSum (B.fee ℓ) (∑ p ∈ B.modes, B.fee ℓ p) := by
  apply hasSum_sum_of_ne_finset_zero
  exact fun p hp ↦ by simp [fee, B.mean_off hp, B.off p hp]

theorem cost_sum (B : Band) (ℓ : ℝ) :
    HasSum (fun p ↦ green ℓ p * B.z p) (B.interactionCost ℓ) := by
  unfold interactionCost
  apply hasSum_sum_of_ne_finset_zero
  exact fun p hp ↦ by simp [B.off p hp]

theorem per_mode (B : Band) (b : Box) (p : Wave) :
    energy b.side p * outside (B.trial b.N) p +
        green b.side p * pairs (B.trial b.N) (B.trial b.N) p / (4 * b.N) ≤
      (B.fee b.side p + ((2 * B.total + 1) / 2 * (green b.side p * B.z p)
        + green b.side p * B.quartic p) / b.N) * mass (B.trial b.N) := by
  by_cases hp : p = 0
  · simp [hp, fee]
  rw [outside, ite_eq_right hp, fee]
  have hn := b.num_pos
  have ht := mul_le_mul_of_nonneg_left (B.first b.N hp) (energy_nonneg b.side p)
  have hw := (B.pairs_upper b.N hp).trans
    (add_le_add (mul_le_mul_of_nonneg_left (B.base_upper b.N hp) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  have hv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (green_nonneg b.side p))
    (by positivity : 0 ≤ 4 * (b.N : ℝ))
  refine (add_le_add ht hv).trans_eq ?_
  field_simp
  ring

theorem trial_upper (B : Band) (b : Box) :
    form b.side (B.trial b.N) ≤
    ((∑ p ∈ B.modes, B.fee b.side p) +
     ((2 * B.total + 1) / 2 * B.interactionCost b.side + B.remainder b.side) / b.N) *
      mass (B.trial b.N) := by
  have hd := B.domain b.N b.side
  have hw := ((Summable.of_abs (point_form b.side_pos hd hd)).hasSum.div_const (4 * (b.N : ℝ)))
  have hl := hd.outside_kinetic.add hw
  have hc := ((B.cost_sum b.side).mul_left ((2 * B.total + 1) / 2)).add
    (B.quartic_sum b.side).hasSum
  have hr := ((B.fee_sum b.side).add (hc.div_const (b.N : ℝ))).mul_right (mass (B.trial b.N))
  exact hl.tsum_eq.symm.trans_le
    ((hl.summable.tsum_le_tsum (B.per_mode b) hr.summable).trans_eq hr.tsum_eq)

theorem upper (B : Band) (h : Ground b ψ) :
    form b.side ψ ≤ (∑ p ∈ B.modes, B.fee b.side p) +
     ((2 * B.total + 1) / 2 * B.interactionCost b.side + B.remainder b.side) / b.N := by
  apply le_of_mul_le_mul_right _ (B.mass_pos b.N)
  exact (h.2.2.2 (B.trial b.N) (B.domain _ _) (B.boson _)).trans (B.trial_upper b)

end Band

end CoulombBEC
