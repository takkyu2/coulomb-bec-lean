module

public import CoulombBEC.WalkLimit
public import CoulombBEC.HeatMoment

/-!
# Relative errors and Gaussian moments, uniform in the spatial endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s : ℝ} {m : ℕ+} {n T : ℕ}

structure ResolvedStep (ℓ s : ℝ) (m : ℕ+) (n : ℕ) : Prop where
  high : ∀ a : Cell m.val, walkHeat ℓ s m n a ≤ 2 * siteHeat ℓ (n*s) (meshSite a)
  low : ∀ a : Cell m.val, siteHeat ℓ (n*s) (meshSite a) ≤ 2 * walkHeat ℓ s m n a
  growth : (𝔼 a, walkHeat ℓ s m n a * stepGrowth ℓ (n*s) (meshSite a)) ≤ 10

theorem resolve_step (hl : 0 < ℓ) (hs : 0 < s) (hn : 0 < n) :
    ∀ᶠ m : ℕ+ in atTop, ResolvedStep ℓ s m n := by
  have ht : 0 < (n:ℝ)*s := by positivity
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (siteHeat_cont hl ht).continuousOn
  have hp := siteHeat_pos hl ht x
  let f := fun z : Site × Site ↦ siteHeat ℓ (n*s) z.2 * stepGrowth ℓ (n*s) z.2
  have hc : Continuous f := ((siteHeat_cont hl ht).mul (stepGrowth_cont _ _)).comp continuous_snd
  filter_upwards [walkHeat_limit hl hs n hn _ (half_pos hp),site_quadrature hc zero_lt_one]
    with m hm ha
  have hh (a : Cell m.val) := show siteHeat ℓ (n*s) x ≤ siteHeat ℓ (n*s) (meshSite a)
    from hx (Set.mem_univ _)
  have hu (a : Cell m.val) : walkHeat ℓ s m n a ≤ 2*siteHeat ℓ (n*s) (meshSite a) := by
    linarith only [hh a,(abs_le.mp (hm a)).2,hp]
  refine ⟨hu, fun a ↦ by linarith only [hh a,(abs_le.mp (hm a)).1], ?_⟩
  refine le_trans (b:=2 * 𝔼 a : Cell m.val, f (0,meshSite a)) ?_ ?_
  · rw [mul_expect]
    refine expect_le_expect fun a _ ↦ ?_
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hu a) (exp_pos _).le
  have he : (∫ z, f (0,z)) ≤ 4 := heat_growth_bound hl ht
  linarith only [(abs_le.mp (ha 0)).2,he]

structure Resolved (ℓ s : ℝ) (m : ℕ+) (T : ℕ) : Prop where
  step : ∀ n : ℕ, 0 < n → n ≤ T → ResolvedStep ℓ s m n
  small : ∀ n : ℕ, n ≤ T → stepMass ℓ s m ^ n ≤ 2
  big : 1/2 ≤ stepMass ℓ s m ^ T

theorem resolve_time (hl : 0 < ℓ) (hs : 0 < s) (T : ℕ) :
    ∀ᶠ m : ℕ+ in atTop, Resolved ℓ s m T := by
  have ht (n : ℕ) : Tendsto (fun m ↦ stepMass ℓ s m ^ n) atTop (𝓝 1) := by
    simpa using (stepMass_limit hl hs).pow n
  have ha : ∀ᶠ m : ℕ+ in atTop, ∀ n : Fin (T+1), 0 < n.val → ResolvedStep ℓ s m n.val :=
    eventually_all.mpr fun n ↦ eventually_all.mpr fun hn ↦ resolve_step hl hs hn
  have hb : ∀ᶠ m : ℕ+ in atTop, ∀ n : Fin (T+1), stepMass ℓ s m ^ n.val ≤ 2 :=
    eventually_all.mpr fun n ↦ (ht n.val).eventually_le_const one_lt_two
  filter_upwards [ha,hb,(ht T).eventually_const_le (by norm_num : (1:ℝ)/2 < 1)]
    with m h₁ h₂ h₃
  exact ⟨fun n hn hu ↦ h₁ ⟨n,by omega⟩ hn,fun n hn ↦ h₂ ⟨n,by omega⟩,h₃⟩

end CoulombBEC
