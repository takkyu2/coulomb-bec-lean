module

public import CoulombBEC.GridEvolution

/-!
# Uniform in time total variation bound and positive mass for finite chains
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {m : ℕ+} {n : ℕ} {b : Box} {E s ρ ε C : ℝ} {u : Sites b.N m → ℝ}

theorem bridgeLink_pos {A : Type} {p : A → A → ℝ} {W : A → ℝ}
    (hp : ∀ x y, 0 < p x y) (hw : ∀ x, 0 < W x) (i : Fin (n+1)) (x y : A) :
    0 < bridgeLink p W n i x y := by
  induction i using Fin.lastCases with
  | last => rw [bridgeLink_end]; exact hp x y
  | cast i =>
    rw [bridgeLink_mid]
    exact mul_pos (hw _) (hp _ _)

theorem GridEndpoint.positive (h : GridEndpoint u) (hs : 0 < s) (E ρ : ℝ)
    (x : Fin (n+2) → Sites b.N m) : 0 < ensemble b E s ρ u x :=
  mul_pos (mul_pos (h.pos _) (prod_pos fun i _ ↦
    bridgeLink_pos (grid_free_pos b.side_pos hs)
      (W:=gridWeight b E s ρ m) (fun _ ↦ exp_pos _) i _ _)) (h.pos _)

theorem GroundMesh.marginal (h : GroundMesh b E s ρ m u ε) (hs : 0 < s)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hn : n*s ≤ 1)
    (i : Fin (n+2)) {H : Sites b.N m → ℝ} (hc : 0 ≤ C) (hh : ∀ x, |H x| ≤ C) :
    |(𝔼 y, ensemble b E s ρ u y * H (y i)) - (𝔼 x, u x^2 * H x)| ≤ 120 * ε * C := by
  have hz : rms (u-u) ≤ 10*ε := by simp [he]
  unfold ensemble
  induction i using Fin.lastCases with
  | last =>
    rw [bridge_final]
    exact rms_error_test h.2.1 he' (h.landing_bound hs.le he hn) hz hc hh
  | cast i =>
    rw [bridge_cut (grid_free_symmetric b.side_pos hs)]
    have ha (k : ℕ) (hk : k ≤ n) : (k:ℝ)*s ≤ 1 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs.le).trans hn
    exact rms_error_test h.2.1 he'
      ((h.march_bound hs.le he (ha _ (Nat.le_of_lt_succ i.isLt))).trans (by linarith only [he]))
      (h.landing_bound hs.le he (ha _ (Nat.sub_le ..))) hc hh

theorem GroundMesh.mass_error (h : GroundMesh b E s ρ m u ε) (hs : 0 < s)
    (he : 0 ≤ ε) (he' : ε ≤ 1) (hn : n*s ≤ 1) :
    |(𝔼 y : Fin (n+2) → Sites b.N m, ensemble b E s ρ u y) - 1| ≤ 120 * ε := by
  have hh := h.marginal hs he he' hn 0 (H:=fun _ ↦ 1) zero_le_one (by simp)
  simpa only [mul_one,← rms_sq,h.2.1,one_pow] using hh

end CoulombBEC
