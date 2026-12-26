module

public import CoulombBEC.TileRates
public import CoulombBEC.TileDisplacement
public import CoulombBEC.TileAverages

/-!
# Conditional score after exposing a fresh tile

Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean
(BH/ChoicesOfPaths.lean, commit 7a1e0cbc6633c42036516b65c4211b0ca1f0aad2,
blob 39189a8a4f819821d2c433f6269b2048c65e4f12; Apache License 2.0, see LICENSE).
Modified for square inverse distance on the periodic continuum grid.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {w n i j v : ℕ} {z : Floor n} {G : Score w n} {a b : ℝ} {f : Draw w → ℝ}

theorem Local.behind (hG : Local i G) (hi : i+1 ≤ j) (hv : v ≤ j) :
    Behind j (fixAt v z G) := by
  intro p hp Y u
  simp only [fixAt,hG.early p (hi.trans hp),drift_early _ _ _ _ (hv.trans hp)]

theorem Local.ahead (hG : Local i G) (hi : j ≤ i) (hv : j ≤ v) :
    Ahead j (fixAt v z G) := by
  intro p hp Y u
  simp only [fixAt,hG.late p (hp.trans hi),drift_done _ _ _ _ (hp.trans hv)]
  congr 1
  abel

theorem to_rate_mul {x y : ℝ} {d : ℕ} (hy : 0 ≤ y)
    (ha : x ≤ a*y)
    (hb : ∀ k, 2*span k ≤ d → x ≤ b*((k:ℝ)+1) / (width k : ℝ)^2 * y) :
    x ≤ rate a b d * y := by
  rcases hy.eq_or_lt with rfl|h
  · simpa using ha
  rw [← div_le_iff₀ h]
  exact to_rate ((div_le_iff₀ h).mpr ha) fun k hk => (div_le_iff₀ h).mpr (hb k hk)

variable [NeZero n]

theorem Budget.disperse (hG : Budget i a b G) (z : Floor n) (v : ℕ) {d : ℕ}
    (hf : ∀ Y, 0 ≤ f Y)
    (hh : ∀ k, 2*span k ≤ d → ∃ p : Tile w, p.1.val = k ∧ ends p ≤ n ∧
      (∀ Y u, f (Function.update Y p u) = f Y) ∧
      ((ends p ≤ i ∧ v ≤ begins p) ∨ (i+1 ≤ begins p ∧ ends p ≤ v))) :
    uniform (fun Y => f Y * fixAt v z G Y) ≤ rate a b d * uniform f := by
  apply to_rate_mul (uniform_nonneg hf)
  · rw [← uniform_scale]
    apply uniform_mono
    intro Y
    rw [mul_comm (f Y)]
    exact mul_le_mul_of_nonneg_right (hG.cap Y _) (hf Y)
  intro k hk
  obtain ⟨p,rfl,hp,he,hs⟩ := hh k hk
  apply uniform_fresh p _ _ _ hf he
  intro Y
  have hcard : (Fintype.card (Token p) : ℝ) = (width p.1.val:ℝ)^2 := by
    simp [Token]
  suffices ∃ r : Token p → Floor n, Function.Injective r ∧
      (∀ u, fixAt v z G (Function.update Y p u) = G Y (r u)) by
    obtain ⟨r,hr,hu⟩ := this
    simp_rw [hu]
    rw [uniform_def,hcard]
    exact div_le_div_of_nonneg_right (hG.mass Y p r hr) (sq_nonneg _)
  rcases hs with ⟨hi,hv⟩|⟨hi,hv⟩
  · refine ⟨fun u => z-drift n Y v + gain n Y p u,?_,?_⟩
    · exact fun _ _ e => gain_inj Y hp (add_left_cancel e)
    · intro u
      simp only [fixAt,hG.late p hi,drift_early _ _ _ _ hv]
  · refine ⟨fun u => z-(drift n Y v+gain n Y p u),?_,?_⟩
    · exact fun _ _ e => gain_inj Y hp (add_left_cancel (sub_right_injective e))
    · intro u
      simp only [fixAt,hG.early p hi,drift_done _ _ _ _ hv]

end Sway

end CoulombBEC
