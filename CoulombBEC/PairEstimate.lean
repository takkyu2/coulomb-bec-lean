module

public import CoulombBEC.Flux

/-!
# Combining exchange and pair creation before bounding the error
-/

@[expose] public section
noncomputable section
open Real Finset

namespace CoulombBEC

namespace Band

variable {N : ℕ} {B : Band} {p q : Wave}

def base (B : Band) (N : ℕ) (q : Wave) :=
  B.avg (fun x : Config N ↦ countMode 0 x * countMode q x - B.addPair q x * √(holes x))

theorem base_neg (B : Band) (N : ℕ) (q : Wave) :
    B.base N (-q) = B.base N q := by
  refine avg_congr fun x hx ↦ ?_
  simp only [addPair, B.even, ← hx.1 q]

theorem flux_zero (B : Band) (N : ℕ) (hq : q ≠ 0) :
    B.flux N 0 q = B.base N q := by
  rw [flux_channels _ _ _ hq, channel_exchange _ _ _ hq, zero_add, neg_zero,
    ite_eq_right hq, twin_create _ _ hq, ← avg_add]
  simp only [base, sub_eq_add_neg]

theorem flux_neg (B : Band) (N : ℕ) (hq : q ≠ 0) :
    B.flux N (-q) q = B.base N q := by
  rw [flux_channels _ _ _ hq, channel_exchange _ _ _ hq, neg_add_cancel,
    ite_eq_right (Ne.symm (neg_ne_zero.mpr (neg_ne_zero.mpr hq))),
    twin_symm, twin_create _ _ (neg_ne_zero.mpr hq), ← avg_add, ← base_neg]
  refine avg_congr fun x _ ↦ ?_
  ring

theorem flux_nonzero (B : Band) (N : ℕ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : p + q ≠ 0) :
    B.flux N p q ≤ 4 * (B.anomalous p * B.anomalous (p+q)) * mass (B.trial N) := by
  rw [flux_channels _ _ _ hq, channel_exchange _ _ _ hq]
  have hh := B.mixed_count N hp hr
  have he := B.mixed_add N hp hr
  have h1 := B.twin_pair N hp hr
  have h2 := B.anomalous_nonneg p
  have h3 := B.anomalous_nonneg (p+q)
  have h4 := B.mass_pos N
  split
  · linarith only [hh, mul_nonneg (mul_nonneg h2 h3) h4.le]
  linarith only [hh,he,h1]

def quartic (B : Band) (q : Wave) := ∑ p ∈ B.modes, B.anomalous p * B.anomalous (p+q)

theorem quartic_nonneg (B : Band) (q : Wave) : 0 ≤ B.quartic q :=
  sum_nonneg fun _ _ ↦ mul_nonneg (B.anomalous_nonneg _) (B.anomalous_nonneg _)

theorem pairs_upper (B : Band) (N : ℕ) (hq : q ≠ 0) :
    pairs (B.trial N) (B.trial N) q ≤
      2 * B.base N q + 4 * B.quartic q * mass (B.trial N) := by
  have h0 : 0 ∉ B.modes := fun h ↦ B.nonzero 0 h rfl
  rw [sum_flux, sum_insert h0, flux_zero _ _ hq]
  have he : (∑ p ∈ B.modes, B.flux N p q) = B.base N q +
      ∑ p ∈ B.modes.erase (-q), B.flux N p q := by
    rw [← flux_neg _ _ hq]
    by_cases h : -q ∈ B.modes
    · exact (add_sum_erase _ _ h).symm
    rw [flux_off B N q (neg_ne_zero.mpr hq) h, zero_add, erase_eq_of_notMem h]
  rw [he, ← add_assoc, ← two_mul]
  refine add_le_add le_rfl ?_
  rw [quartic, mul_sum, sum_mul]
  refine le_trans (sum_le_sum fun p hp ↦ B.flux_nonzero N (B.nonzero p (mem_erase.mp hp).2)
    hq (fun h ↦ (mem_erase.mp hp).1 (eq_neg_of_add_eq_zero_left h))) ?_
  apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
  intro p _ _
  have := B.anomalous_nonneg p
  have := B.anomalous_nonneg (p+q)
  have := B.mass_pos N
  positivity

end Band

end CoulombBEC
