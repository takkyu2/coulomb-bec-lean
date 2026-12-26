module

public import CoulombBEC.WalkQuality
public import CoulombBEC.HeatSlice

/-!
# Volume normalized L² smoothing for an arbitrary, translated single time test
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s C : ℝ} {n T : ℕ} {m : ℕ+}

def walkGain := √(4*heatHeight)

theorem walkGain_pos : 0 < walkGain := sqrt_pos.mpr (mul_pos (by norm_num) heat_height_pos)
theorem walkGain_sq : walkGain^2 = 4*heatHeight := sq_sqrt (mul_pos (by norm_num) heat_height_pos).le

def SpatialBound (ℓ C : ℝ) (G : Cell m.val → ℝ) :=
  ℓ^3 * (𝔼 a, G a^2) ≤ C^2

theorem SpatialBound.move {G : Cell m.val → ℝ} (hg : SpatialBound ℓ C G)
    (x : Cell m.val) : SpatialBound ℓ C (fun y ↦ G (x+y)) := by
  have he : (𝔼 y, G (x+y)^2) = 𝔼 a, G a^2 :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ ↦ rfl)
  simp only [SpatialBound,he]
  exact hg

theorem Resolved.squared (h : Resolved ℓ s m T) (hl : 1 ≤ ℓ) (hs : 0 < s) (ht : T*s ≤ 1)
    (hn : 0 < n) (hu : n ≤ T) :
    (𝔼 a, walkHeat ℓ s m n a ^ 2) ≤ walkGain^2 * ℓ^3 / (sliceRoot (n*s)^3)^2 := by
  have hp : 0 < (n:ℝ)*s := by positivity
  have hv := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hs.le).trans ht
  have hh := h.step n hn hu
  let K := 2 * (heatHeight * ℓ^3 / (√(n*s))^3)
  have hb (a) : walkHeat ℓ s m n a ^ 2 ≤ K * walkHeat ℓ s m n a := by
    rw [sq]
    apply mul_le_mul_of_nonneg_right _ (walkHeat_nn (zero_lt_one.trans_le hl) hs _ _ _)
    exact (hh.high a).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (siteHeat_bound hl hp hv _)) zero_le_two)
  refine (expect_le_expect (s:=univ) (fun a _ ↦ hb a)).trans ?_
  rw [← mul_expect,walkHeat_mass,walkGain_sq,← pow_mul,mul_comm 3 2,pow_mul,slice_sq]
  have hk : 0 < K := by unfold K; have := heat_height_pos; positivity
  refine (mul_le_mul_of_nonneg_left (h.small n hu) hk.le).trans_eq ?_
  unfold K
  ring

theorem Resolved.smooth (h : Resolved ℓ s m T) (hl : 1 ≤ ℓ) (hs : 0 < s) (ht : T*s ≤ 1)
    (hn : 0 < n) (hu : n ≤ T) {G : Cell m.val → ℝ} (hc : 0 ≤ C) (hg : SpatialBound ℓ C G) :
    |𝔼 a, walkHeat ℓ s m n a * G a| ≤ walkGain * C / sliceRoot (n*s)^3 := by
  have hp := sliceRoot_pos (show 0 < (n:ℝ)*s by positivity)
  have hw := walkGain_pos
  refine (rms_cs _ _).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,rms_sq,rms_sq,div_pow,mul_pow]
  refine (mul_le_mul_of_nonneg_right (h.squared hl hs ht hn hu)
    (Finset.expect_nonneg (f:=fun x ↦ G x^2) (s:=univ) fun _ _ ↦ sq_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (sq_nonneg _)) (sq_nonneg _)

end CoulombBEC
