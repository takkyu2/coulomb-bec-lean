module

public import CoulombBEC.FreeTrackLaw

/-!
# Uniform spatial approximation of a continuous heat transition over any fixed number of steps
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s ε : ℝ}

theorem abs_avg {A : Type} [Fintype A] (G : A → ℝ) : |𝔼 x, G x| ≤ 𝔼 x, |G x| := by
  have hc : |((univ : Finset A).card:ℝ)| = (univ : Finset A).card := abs_of_nonneg (by positivity)
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,abs_div,hc]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem walkHeat_limit (hl : 0 < ℓ) (hs : 0 < s) (n : ℕ) (hn : 0 < n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ+ in atTop, ∀ a : Cell m.val,
      |walkHeat ℓ s m n a - siteHeat ℓ (n*s) (meshSite a)| ≤ ε := by
  induction n,hn using Nat.le_induction with
  | base =>
    intro ε he
    exact Eventually.of_forall fun _ _ ↦ by
      simp [walkHeat,finiteWalk_one,gridHeat,he.le]
  | succ n hn ih =>
    intro ε he
    have hp : 0 < (n:ℝ)*s := by positivity
    let f := fun z : Site × Site ↦ siteHeat ℓ s z.2 * siteHeat ℓ (n*s) (z.1-z.2)
    have hc : Continuous f := ((siteHeat_cont hl hs).comp continuous_snd).mul
      ((siteHeat_cont hl hp).comp (continuous_fst.sub continuous_snd))
    filter_upwards [ih (ε/4) (by positivity),site_quadrature hc (half_pos he),
      (stepMass_limit hl hs).eventually_le_const one_lt_two] with m hm ha hw a
    have h₁ := ha (meshSite a)
    have hi : (∫ z, f (meshSite a,z)) = siteHeat ℓ (((n+1:ℕ):ℝ)*s) (meshSite a) := by
      rw [show (((n+1:ℕ):ℝ)*s) = s+n*s by push_cast; ring,← siteHeat_semigroup hl hs hp]
      rfl
    rw [hi] at h₁
    refine (abs_sub_le _ (𝔼 t : Cell m.val, f (meshSite a,meshSite t)) _).trans
      ((add_le_add ?_ h₁).trans_eq (add_halves ε))
    change |(𝔼 t, gridHeat ℓ s m t * walkHeat ℓ s m n (a-t)) - _| ≤ _
    rw [← expect_sub_distrib]
    refine (abs_avg _).trans (le_trans (b:=stepMass ℓ s m * (ε/4)) ?_
      (by linarith only [mul_le_mul_of_nonneg_right hw he.le]))
    rw [stepMass,expect_mul]
    refine expect_le_expect fun t _ ↦ ?_
    unfold f gridHeat
    rw [← mul_sub,abs_mul,abs_of_pos (siteHeat_pos hl hs _),← map_sub]
    exact mul_le_mul_of_nonneg_left (hm _) (siteHeat_pos hl hs _).le

end CoulombBEC
