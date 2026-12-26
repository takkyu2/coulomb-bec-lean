module

public import CoulombBEC.Intermediate

/-!
# Depletion estimates for arbitrary complex ground states
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {ψ : State b.N} {P u : ℝ}

theorem complex_number_bound (h : ComplexGround b ψ) {M : ℝ}
    (hm : ∀ f, Ground b f → depleted b f ≤ M) :
    b.density * (1 - complexQ ψ) ≤ M := by
  have he := h.bound (Q := fun f ↦ b.density * (mass f - qZero f)) (M := M)
    (fun t f ↦ by rw [mass_scale,qZero_scale,← mul_sub,mul_left_comm])
    (fun f hf ↦ by rw [hf.2.2.1]; exact hm f hf)
  rw [← mul_add, sub_add_sub_comm, ← complexMass, h.2.1] at he
  exact he

theorem complex_number_near (h : ComplexGround b ψ) {K M : ℝ}
    (hm : ∀ f, Ground b f → |depleted b f - K| ≤ M) :
    |b.density * (1 - complexQ ψ) - K| ≤ M := by
  have he := h.bound (Q := fun f ↦ |b.density * (mass f - qZero f) - mass f * K|) (M := M)
    (fun t f ↦ by rw [mass_scale, qZero_scale, ← mul_sub, mul_left_comm, mul_assoc (t^2),
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t)])
    (fun f hf ↦ by rw [hf.2.2.1, one_mul]; exact hm f hf)
  refine le_trans ?_ he
  refine le_trans ?_ (abs_add_le _ _)
  rw [sub_add_sub_comm, ← mul_add, ← add_mul, sub_add_sub_comm, ← complexMass,
    h.2.1, one_mul]
  exact le_rfl

theorem finite_depletion (h : ComplexGround b ψ) (hs : SmallBox b P) (hu : 0 < u) :
    b.density * (1 - complexQ ψ) ≤ numberConstant ∧
    |b.density * (1 - complexQ ψ) - boxSum b.side| ≤ numberError b.side P u :=
  ⟨complex_number_bound h (fun _ hf ↦ mesoscopic_bec hf hs),
    complex_number_near h fun _ hf ↦ (mesoscopic_depletion hf hs hu).1⟩

theorem outside_scale {N : ℕ} (t : ℝ) (f : Amp N) (p : Wave) :
    outside (t • f) p = t ^ 2 * outside f p := by
  by_cases hp : p = 0
  · simp [hp]
  simp only [outside,ite_eq_right hp, occupation_scale]

theorem complex_occupation_transfer (h : ComplexGround b ψ) {M : ℝ} (s : Finset Wave)
    (hm : ∀ f, Ground b f →
      ∑ p ∈ s, (1 + energy b.side p) * |outside f p - reference b.side p| ≤ M) :
    ∑ p ∈ s, (1 + energy b.side p) * |occupations ψ p - reference b.side p| ≤ M := by
  let Q (f : Amp b.N) := ∑ p ∈ s, (1 + energy b.side p) *
    |outside f p - mass f * reference b.side p|
  have hs (t : ℝ) (f : Amp b.N) : Q (t • f) = t ^ 2 * Q f := by
    unfold Q
    rw [mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [outside_scale, mass_scale, mul_assoc (t ^ 2), ← mul_sub, abs_mul,
      abs_of_nonneg (sq_nonneg t), mul_left_comm]
  have hh := h.bound hs (M := M) (fun f hf ↦ by
    unfold Q
    simp only [hf.2.2.1,one_mul]
    exact hm f hf)
  unfold Q at hh
  refine le_trans ?_ hh
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (abs_add_le _ _))
    (add_nonneg zero_le_one (energy_nonneg _ _))
  rw [sub_add_sub_comm, ← add_mul, ← complexMass, h.2.1, one_mul]
  exact le_rfl

theorem finite_occupation_error (h : ComplexGround b ψ) (hs : SmallBox b P)
    (hu : 0 < u) (s : Finset Wave) :
    ∑ p ∈ s, (1 + energy b.side p) * |occupations ψ p - reference b.side p| ≤
      b.volume * (numberError b.side P u + kineticError P) :=
  complex_occupation_transfer h s (fun _ hf ↦ (mesoscopic_depletion hf hs hu).2 s)

end CoulombBEC
