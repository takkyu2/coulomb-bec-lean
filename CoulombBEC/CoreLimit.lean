module

public import CoulombBEC.FiniteCore

/-!
# Removing the momentum core in both slots of the unbounded point form
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N}

theorem Domain.abs (hf : Domain ℓ f) : Domain ℓ (fun x ↦ |f x|) := by
  simp only [Domain,sq_abs]
  exact hf

theorem testCut_core (hℓ : 0 < ℓ) (f : Amp N) (n : ℕ) :
    OnCore (free_sublevel_finite hℓ n).toFinset (testCut ℓ n f) := by
  intro x hx
  exact ite_eq_right (fun h ↦ hx ((Set.Finite.mem_toFinset _).mpr h))

theorem core_squares (ℓ : ℝ) (f : Amp N) {w : Config N → ℝ}
    (hs : Summable (fun x ↦ w x * f x ^ 2)) :
    Tendsto (fun n ↦ ∑' x, w x * testCut ℓ n f x ^ 2)
      atTop (𝓝 (∑' x, w x * f x ^ 2)) := by
  refine tendsto_tsum_of_dominated_convergence hs.abs
    (fun x ↦ ((testCut_limit ℓ f x).pow 2).const_mul _)
    (Eventually.of_forall fun n x ↦ ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (testCut_abs _ _ _ _) _)
    (abs_nonneg _)

theorem core_mass (hf : Domain ℓ f) :
    Tendsto (fun n ↦ mass (testCut ℓ n f)) atTop (𝓝 (mass f)) := by
  simpa only [one_mul,mass] using core_squares ℓ f (w := fun _ ↦ 1)
    (by simpa only [one_mul] using hf.1)

theorem core_corr (hf : Domain ℓ f) (hg : Domain ℓ g) (v : Config N) :
    Tendsto (fun n ↦ corr (testCut ℓ n f) (testCut ℓ n g) v) atTop (𝓝 (corr f g v)) := by
  refine tendsto_tsum_of_dominated_convergence (hf.abs.corr_sum hg.abs v)
    (fun x ↦ (testCut_limit _ _ _).mul (testCut_limit _ _ _))
    (Eventually.of_forall fun n x ↦ ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (testCut_abs _ _ _ _) (testCut_abs _ _ _ _) (abs_nonneg _) (abs_nonneg _)

theorem core_corr_bound (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g) (n : ℕ) (v : Config N) :
    |corr (testCut ℓ n f) (testCut ℓ n g) v| ≤ corr (fun x ↦ |f x|) (fun x ↦ |g x|) v := by
  have hh := (testCut_domain hℓ n f).corr_sum (testCut_domain hℓ n g) v
  refine (abs_tsum hh).trans (hh.abs.tsum_le_tsum ?_ (hf.abs.corr_sum hg.abs _))
  intro x
  rw [abs_mul]
  exact mul_le_mul (testCut_abs _ _ _ _) (testCut_abs _ _ _ _) (abs_nonneg _) (abs_nonneg _)

theorem core_interaction_limit (hℓ : 0 < ℓ) (hf : Domain ℓ f) (hg : Domain ℓ g) :
    Tendsto (fun n ↦ interaction (green ℓ) (testCut ℓ n f) (testCut ℓ n g))
      atTop (𝓝 (interaction (green ℓ) f g)) := by
  have hp (p : Wave) : Tendsto (fun n ↦ pairs (testCut ℓ n f) (testCut ℓ n g) p)
      atTop (𝓝 (pairs f g p)) := by
    unfold pairs
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    by_cases h : i = j
    · simp [h]
    simpa only [ite_eq_right h] using core_corr hf hg (transfer i j p)
  unfold interaction
  refine Tendsto.div_const (tendsto_tsum_of_dominated_convergence
    (interaction_summable hℓ hf.abs hg.abs (abs_green_le ℓ))
      (fun p ↦ (hp p).const_mul _) (Eventually.of_forall fun n p ↦ ?_)) _
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (green_nonneg _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (green_nonneg _ _)
  unfold pairs
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_))
  split_ifs
  · simp
  exact core_corr_bound hℓ hf hg n _

theorem core_form_limit (hℓ : 0 < ℓ) (hf : Domain ℓ f) :
    Tendsto (fun n ↦ form ℓ (testCut ℓ n f)) atTop (𝓝 (form ℓ f)) :=
  (core_squares ℓ f hf.2).add (core_interaction_limit hℓ hf hf)

end CoulombBEC
