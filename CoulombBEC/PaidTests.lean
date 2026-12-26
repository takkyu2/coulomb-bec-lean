module

public import CoulombBEC.PinnedAverage
public import CoulombBEC.WalkSmoothing
public import CoulombBEC.WalkProduct

/-!
# Free path product estimate with one denominator for the pinned endpoint
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {I : Type} [LinearOrder I] {T : ℕ} {ℓ s τ B C : ℝ} {m : ℕ+}
  {J : I → Finset (Fin T)} {u : Finset I} {G : I → Cell m.val → ℝ}

def bridgeRate (C : ℝ) := (16 * walkGain * C)⁻¹

theorem bridgeRate_pos (hc : 0 < C) : 0 < bridgeRate C := by
  have := walkGain_pos
  unfold bridgeRate
  positivity

omit [LinearOrder I] in
theorem Resolved.pays_step (h : Resolved ℓ s m T) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : T*s ≤ 1) (hc : 0 < C) (hg : ∀ i ∈ u, SpatialBound ℓ C (G i)) :
    SmallInsertions (gridHeat ℓ s m) (fun i z ↦ bridgeRate C * s * G i z) u s T := by
  intro i hi n hn hu x
  have hp := h.smooth hl hs ht hn hu hc.le ((hg i hi).move x)
  have hv := bridgeRate_pos hc
  have hm (a) : finiteWalk (gridHeat ℓ s m) n a * (bridgeRate C * s * G i (x+a)) =
      bridgeRate C * s * (walkHeat ℓ s m n a * G i (x+a)) := mul_left_comm _ _ _
  simp_rw [hm,← mul_expect]
  refine (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hp) (mul_pos hv hs).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.mass_low (zero_lt_one.trans_le hl) hs hu)
    (div_nonneg (bridgeSlice_nn hs n) (by norm_num)))
  have hw := walkGain_pos
  have hq := sliceRoot_pos (show 0 < (n:ℝ)*s by positivity)
  rw [bridgeRate,bridgeSlice]
  apply le_of_eq
  field_simp
  ring

def pinnedSteps (ℓ s : ℝ) (T : ℕ) (y : Cell m.val) (H : (Fin T → Cell m.val) → ℝ) :=
  stepAvg (gridHeat ℓ s m) (fun x ↦ H x * atom (y - ∑ i, x i))

theorem Resolved.stage_product (h : Resolved ℓ s m T) (hl : 1 ≤ ℓ) (hs : 0 < s)
    (ht : T*s = τ) (hτ : 0 < τ) (hu : τ ≤ 1) {y : Cell m.val}
    (hy : siteRadius ℓ (meshSite y) ≤ B/128) (hc : 0 < C)
    (hn : ∀ i ∈ u, ∀ a, 0 ≤ G i a) (hg : ∀ i ∈ u, SpatialBound ℓ C (G i))
    (hj : ∀ i ∈ u, (J i).Nonempty) (hi : StrictMonoOn J (u:Set I))
    {r : Finset (Fin T)} (hr : 2*r.card ≤ T) (hr' : ∀ i ∈ u, J i ⊆ r) :
    pinnedSteps ℓ s T y (stageProduct u J (fun i z ↦ bridgeRate C * s * G i z)) ≤
      4 * (pinFactor B τ * walkHeat ℓ s m T y) := by
  let L := fun i z ↦ bridgeRate C * s * G i z
  have hp := zero_lt_one.trans_le hl
  have hx (i) (h₁ : i ∈ u) (z) : 0 ≤ L i z :=
    mul_nonneg (mul_pos (bridgeRate_pos hc) hs).le (hn i h₁ z)
  have hh (x) : 0 ≤ stageProduct u J L x := prod_nonneg fun i h₁ ↦
    add_nonneg zero_le_one (hx i h₁ _)
  refine (h.pinned_avg hl hs ht hτ hu hy hr (stage_at hr' L) hh).trans
    (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pinFactor_pos ..).le (walkHeat_nn hp hs _ _ _)))
  have ht' := ht.le.trans hu
  refine (stage_bound (fun a ↦ (gridHeat_pos hp hs m a).le)
    hs ht' hx (h.pays_step hl hs ht' hc hg) hj hi).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.small T le_rfl) zero_le_two).trans (by norm_num)

end CoulombBEC
