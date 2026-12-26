module

public import CoulombBEC.TailVolume
public import CoulombBEC.MeterStep

/-!
# Uniform counts in a quadratic-growth family of observation sites
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {ℓ K L : ℝ} {z : Q → Site}

def halfPile (ℓ : ℝ) (m : ℕ) (z : Q → Site) (x : Site) :=
  ∑ q, halfTail m (siteRadius ℓ (x-z q))

structure AreaCount (ℓ L : ℝ) (z : Q → Site) : Prop where
  scale : 1 ≤ L
  count : ∀ x R, 1 ≤ R → (∑ q, reached ℓ R (x-z q)) ≤ L*R^2

theorem halfPile_nn (hl : 0 < ℓ) (m : ℕ) (z : Q → Site) (x : Site) :
    0 ≤ halfPile ℓ m z x := sum_nonneg fun _ _ ↦ (halfTail_pos _ (radius_nn hl _)).le

theorem halfPile_pos [Nonempty Q] (hl : 0 < ℓ) (m : ℕ) (z : Q → Site) (x : Site) :
    0 < halfPile ℓ m z x :=
  sum_pos (fun _ _ ↦ halfTail_pos _ (radius_nn hl _)) univ_nonempty

theorem halfPile_cont (hl : 0 < ℓ) (m : ℕ) (z : Q → Site) :
    Continuous (halfPile ℓ m z) :=
  continuous_finsetSum _ fun _ _ ↦ (halfTail_cont m hl).comp (continuous_id.sub continuous_const)

theorem halfPile_volume (hl : 0 < ℓ) (z : Q → Site) :
    physicalMass ℓ (halfPile ℓ 3 z) ≤ volumeHalf * Fintype.card Q := by
  have hi (q : Q) (_ : q ∈ univ) : Integrable
      (fun x ↦ halfTail 3 (siteRadius ℓ (x-z q))) volume :=
    cont_int ((halfTail_cont 3 hl).comp (continuous_id.sub continuous_const))
  unfold halfPile physicalMass
  rw [integral_finsetSum _ hi,mul_sum]
  have he (q : Q) : (∫ x, halfTail 3 (siteRadius ℓ (x-z q))) =
      ∫ x, halfTail 3 (siteRadius ℓ x) :=
    integral_sub_right_eq_self (fun x ↦ halfTail 3 (siteRadius ℓ x)) (z q)
  simp only [he,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (halfTail_volume hl) (by positivity)

theorem halfPile_local (hl : 0 < ℓ) (z : Q → Site) :
    ComparableWeight ℓ 16 (halfPile ℓ 3 z) := by
  intro x y hxy
  rw [halfPile,halfPile,mul_sum]
  refine sum_le_sum fun q _ ↦ halfTail_near (radius_nn hl _) (radius_nn hl _) ?_
  have he := siteRadius_sub hl y (z q) x
  rw [radius_flip _ y x,radius_flip _ (z q) x] at he
  linarith only [he,hxy]

theorem halfPile_marks {b : Box} (z : Q → Site) (X : Torus b.N) :
    markFoot b z X ≤ 625 * siteTally (halfPile b.side 3 z) X := by
  rw [markFoot,sum_comm,siteTally,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [halfPile,mul_sum]
  exact sum_le_sum fun _ _ ↦ halfTail_covers b.side_pos _

namespace AreaCount
variable (h : AreaCount ℓ L z)
include h

theorem low (hl : 0 < ℓ) (x : Site) :
    halfPile ℓ 2 z x ≤ 32 * L := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1+ℓ) (by norm_num : (1:ℝ)<4)
  refine (sum_le_sum (s:=univ) (fun q _ ↦ halfTail_block hl hm 2 (x-z q))).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  refine (halfTail_mass (m:=2) (G:=fun n ↦ ∑ q, reached ℓ (4^(n+1)) (x-z q))
    (zero_le_one.trans h.scale) (fun n ↦ h.count x _ (one_le_pow₀ (by norm_num))) m).trans_eq ?_
  ring

theorem cube (hl : 0 < ℓ) (x : Site) : cubePile ℓ z x ≤ 32 * L :=
  le_trans (sum_le_sum fun _ _ ↦ cubeTail_le (radius_nn hl _)) (h.low hl x)

theorem square (hl : 0 < ℓ) (x : Site) :
    cubePile ℓ z x ^2 ≤ 32 * L * halfPile ℓ 3 z x := by
  have he : cubePile ℓ z x ^ 2 ≤ halfPile ℓ 2 z x * halfPile ℓ 3 z x := by
    have hh := Real.sum_sqrt_mul_sqrt_le univ
      (fun q ↦ (halfTail_pos 2 (radius_nn hl (x-z q))).le)
      (fun q ↦ (halfTail_pos 3 (radius_nn hl (x-z q))).le)
    unfold cubePile
    simp only [cubeTail_factor (radius_nn hl _)]
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hh 2).trans_eq ?_
    change (Real.sqrt (halfPile ℓ 2 z x) * Real.sqrt (halfPile ℓ 3 z x))^2 = _
    rw [mul_pow,Real.sq_sqrt (halfPile_nn hl _ _ _),Real.sq_sqrt (halfPile_nn hl _ _ _)]
  exact he.trans (mul_le_mul_of_nonneg_right (h.low hl x) (halfPile_nn hl _ _ _))

end AreaCount

end CoulombBEC
