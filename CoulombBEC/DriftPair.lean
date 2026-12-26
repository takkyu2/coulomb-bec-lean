module

public import CoulombBEC.WagerCost

/-!
# One-track and two-track insertion errors from the same conditional drifts
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {N : ℕ} {A : Type} [Fintype A] [Zero A] [DecidableEq A]
  {M : (Fin N → A) → ℝ} {ζ : A → ℝ} {i j : Fin N}

theorem drift_linear (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (i : Fin N)
    {G : (Fin N → A) → ℝ} (hg : ∀ x, G x = G (preceding i x)) (hb : ∀ x, |G x| ≤ 1) :
    (𝔼 x, M x * (G x * ζ (x i)))^2 ≤ (𝔼 x, M x) * driftCost M ζ i := by
  let f := fun x ↦ √(M x) * G x
  let g := fun x ↦ √(M x) * trackDrift M ζ i x
  have he (x) : f x * g x = M x * (G x * trackDrift M ζ i x) := by
    rw [show f x * g x = (√(M x))^2 * (G x * trackDrift M ζ i x) by unfold f g; ring,
      sq_sqrt (hm x).le]
  have hu : rms f ^ 2 ≤ 𝔼 x, M x := by
    rw [rms_sq]
    refine expect_le_expect fun x _ ↦ ?_
    unfold f
    rw [mul_pow,sq_sqrt (hm x).le]
    exact mul_le_of_le_one_right (hm x).le (by
      have := (abs_le.mp (hb x))
      nlinarith only [this.1,this.2])
  have hv : rms g ^ 2 = driftCost M ζ i := by
    rw [rms_sq]
    refine expect_congr rfl fun x _ ↦ ?_
    unfold g
    rw [mul_pow,sq_sqrt (hm x).le]
  have h := pow_le_pow_left₀ (abs_nonneg _) (rms_cs f g) 2
  rw [sq_abs,mul_pow,hv] at h
  simp_rw [he] at h
  rw [drift_mean hm ζ i hg]
  exact h.trans (mul_le_mul_of_nonneg_right hu (driftCost_nn hm ζ i))

theorem drift_single (hm : ∀ x, 0 < M x) (ζ : A → ℝ) (i : Fin N) :
    (𝔼 x, M x * ζ (x i))^2 ≤ (𝔼 x, M x) * driftCost M ζ i := by
  simpa only [one_mul] using drift_linear hm ζ i (G:=fun _ ↦ 1) (fun _ ↦ rfl) (by simp)

theorem drift_double (hm : ∀ x, 0 < M x) (hz : ∀ a, |ζ a| ≤ 1) (hij : i ≠ j) :
    (𝔼 x, M x * (ζ (x i) * ζ (x j)))^2 ≤ (𝔼 x, M x) *
      (driftCost M ζ i + driftCost M ζ j) := by
  have hp := Finset.expect_nonneg (s:=univ) fun x _ ↦ (hm x).le
  rcases hij.lt_or_gt with h|h
  · exact (drift_linear hm ζ j (G:=fun x ↦ ζ (x i))
      (fun x ↦ congrArg ζ (preceding_lt h x).symm) (fun _ ↦ hz _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (driftCost_nn hm ζ i)) hp)
  · have hswap (x : Fin N → A) := mul_comm (ζ (x i)) (ζ (x j))
    simp_rw [hswap]
    exact (drift_linear hm ζ i (G:=fun x ↦ ζ (x j))
      (fun x ↦ congrArg ζ (preceding_lt h x).symm) (fun _ ↦ hz _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (driftCost_nn hm ζ j)) hp)

end CoulombBEC
