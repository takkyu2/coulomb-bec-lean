module

public import CoulombBEC.Density

/-!
# Lower form bound and a preliminary finite-box depletion bound

The latter deliberately retains the lowest nonzero momentum. It is used for
bounded sides only. No uniform infrared estimate follows by this argument.
-/

@[expose] public section
noncomputable section
open Filter Finset Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ K : ℝ} {ψ : Amp N} {v : Wave → ℝ}

theorem cut_lower (hℓ : 0 < ℓ) (hN : 0 < (N : ℝ)) (hK : 0 < K)
    (hψ : Domain ℓ ψ) (hv : ∀ p, 0 ≤ v p ∧ v p ≤ green ℓ p) :
    -(ℓ ^ 3 * shellConstant * K ^ 2 / 4) * mass ψ ≤ cutInteraction hℓ K v ψ ψ := by
  have hsum : ∑ q ∈ retained hℓ K, v q ≤ ℓ ^ 3 * shellConstant * K ^ 2 :=
    (sum_le_sum fun q _ ↦ (hv q).2).trans (coulomb_low hℓ (sq_pos_of_pos hK) _
      fun q hq ↦ (mem_retained _ _ _).mp hq)
  rw [cutInteraction, le_div_iff₀ (by positivity)]
  calc
    _ = (ℓ ^ 3 * shellConstant * K ^ 2) * -(N * mass ψ) := by ring
    _ ≤ (∑ q ∈ retained hℓ K, v q) * -(N * mass ψ) :=
      mul_le_mul_of_nonpos_right hsum (neg_nonpos.mpr (mul_nonneg hN.le (mass_nonneg _)))
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (pairs_lower hψ q) (hv q).1

theorem form_lower (hℓ : 0 < ℓ) (hN : 0 < (N : ℝ)) (hK : 0 < K) (hψ : Domain ℓ ψ) :
    kinetic ℓ ψ - ℓ ^ 3 * shellConstant * K ^ 2 / 4 * mass ψ -
      rowConstant ℓ / (4 * K) * cost ℓ ψ ≤ form ℓ ψ := by
  have h0 := cut_lower hℓ hN hK hψ (v := green ℓ) (fun p ↦ ⟨green_nonneg _ _, le_rfl⟩)
  have h1 := (abs_le.mp (point_tail hℓ hN hK hψ hψ (abs_green_le _))).1
  unfold form
  rw [show rowConstant ℓ / (8 * K) = (rowConstant ℓ / (4 * K)) / 2 by ring] at h1
  linarith

def lowerCost (ℓ : ℝ) (N : ℕ) := ℓ ^ 3 * shellConstant * rowConstant ℓ ^ 2 / 4 + N / 4

theorem lowerCost_nonneg (hℓ : 0 < ℓ) (N : ℕ) : 0 ≤ lowerCost ℓ N := by
  have := shellConstant_pos
  unfold lowerCost
  positivity

/-- Coercivity at each fixed side and particle number. -/
theorem coercive (hℓ : 0 < ℓ) (hN : 0 < (N : ℝ)) (hψ : Domain ℓ ψ) :
    (3 / 4 : ℝ) * kinetic ℓ ψ - lowerCost ℓ N * mass ψ ≤ form ℓ ψ := by
  have h := form_lower hℓ hN (rowConstant_pos hℓ) hψ
  rw [show rowConstant ℓ / (4 * rowConstant ℓ) = 1 / 4 by
    have := rowConstant_pos hℓ; field_simp, cost] at h
  unfold lowerCost
  linarith

theorem form_bddBelow (b : Box) :
    BddBelow {e : ℝ | ∃ ψ : Amp b.N, Domain b.side ψ ∧ Boson ψ ∧ mass ψ = 1 ∧
      form b.side ψ = e} := by
  refine ⟨-lowerCost b.side b.N, ?_⟩
  rintro _ ⟨ψ, hd, _, hm, rfl⟩
  have h := coercive b.side_pos b.num_pos hd
  rw [hm] at h
  linarith [kinetic_nonneg b.side ψ]

theorem preliminary_kinetic {b : Box} {f : Amp b.N} (h : Ground b f)
    (hK : rowConstant b.side ≤ K) :
    kinetic b.side f ≤ b.volume * shellConstant * K ^ 2 + rowConstant b.side / K * b.N := by
  have hp := (rowConstant_pos b.side_pos).trans_le hK
  have he := (form_lower b.side_pos b.num_pos hp h.1).trans (ground_energy_nonpos h)
  rw [cost, h.2.2.1] at he
  rw [show rowConstant b.side / (4 * K) = rowConstant b.side / K / 4 by ring] at he
  have hd : rowConstant b.side / K ≤ 1 := (div_le_one hp).mpr hK
  have hkin := kinetic_nonneg b.side f
  unfold Box.volume
  linarith [mul_le_mul_of_nonneg_right hd hkin, mul_nonneg (pow_nonneg b.side_pos.le 3)
    (mul_nonneg shellConstant_pos.le (sq_nonneg K)),
    mul_nonneg (div_nonneg (rowConstant_pos b.side_pos).le hp.le) b.num_pos.le]

theorem preliminary_depletion {b : Box} {f : Amp b.N} (h : Ground b f)
    (hK : rowConstant b.side ≤ K) :
    mesh b.side ^ 2 * (1 - qZero f) ≤
      shellConstant * K ^ 2 / b.density + rowConstant b.side / K := by
  have he := (poincare_finite b.side_pos b.num_pos h.1 h.2.2.1).trans (preliminary_kinetic h hK)
  apply (mul_le_mul_iff_right₀ b.num_pos).mp
  rw [mul_left_comm (b.N : ℝ) (mesh b.side ^ 2)]
  refine he.trans_eq ?_
  have hp := (rowConstant_pos b.side_pos).trans_le hK
  have hn := b.num_pos
  have hv := b.vol_pos
  rw [Box.density]
  field_simp

/-- Simultaneous growth with an explicit side-dependent bound. -/
theorem preliminary_rate {b : Box} {f : Amp b.N} (h : Ground b f)
    (hK : rowConstant b.side ≤ K) (hd : K ^ 3 ≤ b.density) :
    1 - qZero f ≤ (shellConstant + rowConstant b.side) / (K * mesh b.side ^ 2) := by
  have hp := (rowConstant_pos b.side_pos).trans_le hK
  have hm := mesh_pos b.side_pos
  have h1 := preliminary_depletion h hK
  have h2 : shellConstant * K ^ 2 / b.density ≤ shellConstant / K := by
    rw [div_le_div_iff₀ b.density_pos hp]
    calc
      _ = shellConstant * K ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd shellConstant_pos.le
  rw [le_div_iff₀ (by positivity)]
  rw [mul_comm, mul_assoc, ← le_div_iff₀' hp, add_div]
  exact h1.trans (add_le_add h2 le_rfl)

end CoulombBEC
