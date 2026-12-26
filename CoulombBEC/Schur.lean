module

public import CoulombBEC.Domain
public import CoulombBEC.Green

/-!
# Relative form bound before removing the momentum cutoff

Young's inequality is used with weights on the *same* particle before and
after a transfer. A sum over labels therefore costs one copy of the kinetic
energy, rather than N copies.
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ K : ℝ} {ψ φ : Amp N} {i j : Fin N}

/-- A row of the comparison kernel after one momentum transfer. -/
def ticket (ℓ : ℝ) (ψ : Amp N) (i : Fin N) (q : Wave) (x : Config N) :=
  (1 + energy ℓ (x i)) * ψ x ^ 2 * weight ℓ (x i + q)

theorem ticket_nonneg (ℓ : ℝ) (ψ : Amp N) (i : Fin N) (q : Wave) (x : Config N) :
    0 ≤ ticket ℓ ψ i q x :=
  mul_nonneg (mul_nonneg (add_nonneg zero_le_one (energy_nonneg _ _)) (sq_nonneg _))
    (weight_pos _ _).le

theorem Domain.ticket_sum (hψ : Domain ℓ ψ) (i : Fin N) (q : Wave) :
    Summable (ticket ℓ ψ i q) :=
  (hψ.particle i).of_nonneg_of_le (ticket_nonneg _ _ _ _) fun _ ↦
    mul_le_of_le_one_right
      (mul_nonneg (add_nonneg zero_le_one (energy_nonneg _ _)) (sq_nonneg _))
      (weight_le _ _)

private theorem young_row {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (a b : ℝ) :
    2 * |a * b| ≤ A * a ^ 2 * (1 / B) + B * b ^ 2 * (1 / A) := by
  rw [abs_mul]
  field_simp
  nlinarith [sq_nonneg (A * |a| - B * |b|), sq_abs (A * a), sq_abs (B * b),
    congrArg (fun x ↦ A ^ 2 * x) (sq_abs a), congrArg (fun x ↦ B ^ 2 * x) (sq_abs b)]

theorem ticket_point (hij : i ≠ j) (ℓ : ℝ) (ψ φ : Amp N) (q : Wave) (x : Config N) :
    2 * |ψ x * φ (x + transfer i j q)| ≤
      ticket ℓ ψ i q x + ticket ℓ φ i (-q) (x + transfer i j q) := by
  simp only [ticket, Pi.add_apply, transfer_fst hij, add_neg_cancel_right, weight]
  exact young_row (add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _))
    (add_pos_of_pos_of_nonneg one_pos (energy_nonneg _ _)) _ _

theorem corr_tickets (hij : i ≠ j) (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) (q : Wave) :
    2 * |corr ψ φ (transfer i j q)| ≤
      (∑' x, ticket ℓ ψ i q x) + ∑' x, ticket ℓ φ i (-q) x := by
  have ht := hψ.ticket_sum i q
  have ht' := shift_series (hφ.ticket_sum i (-q)) (transfer i j q)
  have h := ((hψ.corr_sum hφ (transfer i j q)).abs.mul_left 2).tsum_le_tsum
    (ticket_point hij ℓ ψ φ q) (ht.add ht')
  rw [tsum_mul_left, ht.tsum_add ht', tsum_shift (ticket ℓ φ i (-q))] at h
  exact (mul_le_mul_of_nonneg_left (abs_tsum (hψ.corr_sum hφ _)) (by norm_num : (0 : ℝ) ≤ 2)).trans h

theorem ticket_row (hℓ : 0 < ℓ) (hK : 0 < K) (hψ : Domain ℓ ψ) (i : Fin N)
    {σ : Wave → Wave} (hinj : Function.Injective σ)
    (s : Finset Wave) (hs : ∀ q ∈ s, (K ^ 2) ^ 2 ≤ energy ℓ q) :
    ∑ q ∈ s, green ℓ q * (∑' x, ticket ℓ ψ i (σ q) x) ≤
      rowConstant ℓ / K * particleCost ℓ ψ i := by
  have hsum : ∀ q ∈ s, Summable (fun x ↦ green ℓ q * ticket ℓ ψ i (σ q) x) :=
    fun q _ ↦ (hψ.ticket_sum i (σ q)).mul_left _
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hsum, particleCost, ← tsum_mul_left]
  refine (summable_sum hsum).tsum_le_tsum ?_ ((hψ.particle i).mul_left _)
  intro x
  have he : Function.Injective (fun q ↦ x i + σ q) :=
    fun _ _ h ↦ hinj (add_left_cancel h)
  calc
    _ = (∑ q ∈ s, green ℓ q * weight ℓ (x i + σ q)) *
        ((1 + energy ℓ (x i)) * ψ x ^ 2) := by
      rw [sum_mul]
      exact sum_congr rfl fun q _ ↦ by unfold ticket; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (green_row hℓ hK s hs he)
      (mul_nonneg (add_nonneg zero_le_one (energy_nonneg _ _)) (sq_nonneg _))

theorem corr_high (hℓ : 0 < ℓ) (hK : 0 < K) (hij : i ≠ j)
    (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) (s : Finset Wave)
    (hs : ∀ q ∈ s, (K ^ 2) ^ 2 ≤ energy ℓ q) :
    2 * ∑ q ∈ s, green ℓ q * |corr ψ φ (transfer i j q)| ≤
      rowConstant ℓ / K * (particleCost ℓ ψ i + particleCost ℓ φ i) := by
  rw [mul_sum, mul_add (rowConstant ℓ / K)]
  refine le_trans ?_ (add_le_add (ticket_row hℓ hK hψ i Function.injective_id s hs)
    (ticket_row hℓ hK hφ i (σ := fun q ↦ -q) neg_injective s hs))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  rw [mul_left_comm (2 : ℝ), ← mul_add]
  exact mul_le_mul_of_nonneg_left (corr_tickets hij hψ hφ q) (green_nonneg _ _)

theorem pairs_high (hℓ : 0 < ℓ) (hK : 0 < K)
    (hψ : Domain ℓ ψ) (hφ : Domain ℓ φ) (s : Finset Wave)
    (hs : ∀ q ∈ s, (K ^ 2) ^ 2 ≤ energy ℓ q) :
    2 * ∑ q ∈ s, |green ℓ q * pairs ψ φ q| ≤
      N * (rowConstant ℓ / K) *
        (N * mass ψ + kinetic ℓ ψ + (N * mass φ + kinetic ℓ φ)) := by
  let f (i j : Fin N) (q : Wave) :=
    if i = j then 0 else green ℓ q * |corr ψ φ (transfer i j q)|
  calc
    _ ≤ 2 * ∑ q ∈ s, ∑ i, ∑ j, f i j q := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ ↦ ?_) (by norm_num)
      simp only [abs_mul, abs_of_nonneg (green_nonneg ℓ q), pairs]
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (green_nonneg _ _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (green_nonneg _ _)).trans ?_
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun j _ ↦ by unfold f; split_ifs <;> simp)
    _ = ∑ i, ∑ j, 2 * ∑ q ∈ s, f i j q := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun i _ ↦ by rw [sum_comm, mul_sum]
    _ ≤ ∑ i : Fin N, ∑ _j : Fin N, rowConstant ℓ / K *
          (particleCost ℓ ψ i + particleCost ℓ φ i) := by
      refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
      by_cases h : i = j
      · simp only [f, ite_eq_left h, sum_const_zero, mul_zero]
        exact mul_nonneg (div_nonneg (rowConstant_pos hℓ).le hK.le)
          (add_nonneg (particleCost_nonneg _ _ _) (particleCost_nonneg _ _ _))
      simpa only [f, ite_eq_right h] using corr_high hℓ hK h hψ hφ s hs
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
        sum_add_distrib, hψ.sum_cost, hφ.sum_cost]
      ring

end CoulombBEC
