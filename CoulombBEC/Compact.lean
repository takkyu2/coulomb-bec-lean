module

public import CoulombBEC.Coercive

/-!
# Compactness at fixed volume

Vanishing tails in the variable with finite sublevel sets supply compactness.
Only after fixing the particle number and box is this argument used.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

section Limit

variable {ι : Type*} {u : ℕ → ι → ℝ} {v : ι → ℝ} {B : ℝ}

/-- A pointwise limit of nonnegative series with a common bound. -/
theorem series_fatou (hp : ∀ x, 0 ≤ v x)
    (ht : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hb : ∀ s : Finset ι, ∀ n, ∑ x ∈ s, u n x ≤ B) :
    Summable v ∧ ∑' x, v x ≤ B := by
  have h : ∀ s : Finset ι, ∑ x ∈ s, v x ≤ B :=
    fun s ↦ le_of_tendsto' (tendsto_finsetSum s (fun x _ ↦ ht x)) (hb s)
  exact ⟨summable_of_sum_le hp h, Real.tsum_le_of_sum_le hp h⟩

/-- Convergence of uniformly approximable sequences. -/
theorem tendsto_approx {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ ε > (0 : ℝ), ∃ (g : ℕ → ℝ) (b : ℝ),
      Tendsto g atTop (𝓝 b) ∧ (∀ n, |f n - g n| ≤ ε) ∧ |a - b| ≤ ε) :
    Tendsto f atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨g, b, hg, h1, h2⟩ := h (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp hg (ε / 3) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  linarith [abs_sub_le (f n) (g n) a, abs_sub_le (g n) b a, abs_sub_comm b a, h1 n]

/-- Tightness in arbitrary finite sets suffices even for signed series. -/
theorem series_tight
    (ht : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (v x)))
    (hu : ∀ n, Summable (u n)) (hv : Summable v)
    (hb : ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∀ t : Finset ι, Disjoint t s →
      ∀ n, ∑ x ∈ t, |u n x| ≤ ε) :
    Tendsto (fun n ↦ ∑' x, u n x) atTop (𝓝 (∑' x, v x)) := by
  classical
  refine tendsto_approx fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := hb ε hε
  refine ⟨fun n ↦ ∑ x ∈ s, u n x, ∑ x ∈ s, v x,
    tendsto_finsetSum s (fun x _ ↦ ht x), ?_, ?_⟩
  · intro n
    refine le_of_tendsto (((hu n).hasSum.sub_const (∑ x ∈ s, u n x)).abs) ?_
    filter_upwards [eventually_ge_atTop s] with t ht'
    change |∑ x ∈ t, u n x - ∑ x ∈ s, u n x| ≤ ε
    rw [← sum_sdiff_eq_sub ht']
    exact (abs_sum_le_sum_abs _ _).trans (hs _ sdiff_disjoint n)
  · refine le_of_tendsto ((hv.hasSum.sub_const (∑ x ∈ s, v x)).abs) ?_
    filter_upwards [eventually_ge_atTop s] with t ht'
    change |∑ x ∈ t, v x - ∑ x ∈ s, v x| ≤ ε
    rw [← sum_sdiff_eq_sub ht']
    exact (abs_sum_le_sum_abs _ _).trans
      (le_of_tendsto' (tendsto_finsetSum _ (fun x _ ↦ (ht x).abs)) (hs _ sdiff_disjoint))

end Limit

variable {N : ℕ} {ℓ B C : ℝ} {u : ℕ → Amp N} {f : Amp N}

theorem kinetic_limit (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) ≤ C)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (ht : Tendsto u atTop (𝓝 f)) :
    Domain ℓ f ∧ kinetic ℓ f ≤ B := by
  have h := tendsto_pi_nhds.mp ht
  have h1 := series_fatou (v := fun x ↦ f x ^ 2) (fun _ ↦ sq_nonneg _)
    (fun x ↦ (h x).pow 2) (fun s n ↦
      ((hd n).1.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans (hm n))
  have h2 := series_fatou (v := fun x ↦ free ℓ x * f x ^ 2)
    (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _))
    (fun x ↦ ((h x).pow 2).const_mul (free ℓ x)) (fun s n ↦
      ((hd n).2.sum_le_tsum s (fun _ _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _))).trans (hk n))
  exact ⟨⟨h1.1, h2.1⟩, h2.2⟩

theorem point_subseq (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) = 1) :
    ∃ f : Amp N, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 f) := by
  have hc := isCompact_pi_infinite (ι := Config N) (fun _ ↦
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1)))
  have hu : ∀ n, ∀ x, u n x ∈ Set.Icc (-1 : ℝ) 1 := by
    intro n x
    have he := ((hd n).point_le x).trans_eq (hm n)
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨g, _, σ, hσ, ht⟩ := hc.tendsto_subseq (x := u) hu
  exact ⟨g, σ, hσ, ht⟩

theorem corr_tight (hℓ : 0 < ℓ) (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) ≤ C)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (v : Config N) :
    ∀ ε > (0 : ℝ), ∃ s : Finset (Config N), ∀ t : Finset (Config N), Disjoint t s →
      ∀ n, ∑ x ∈ t, |u n x * u n (x + v)| ≤ ε := by
  intro ε hε
  have hb := (kinetic_nonneg ℓ _).trans (hk 0)
  have hc := (mass_nonneg _).trans (hm 0)
  let R := (3 * B + 2 * free ℓ v * C + 1) / ε
  have hR : 0 < R := by have := free_nonneg ℓ v; unfold R; positivity
  let s : Finset (Config N) := (free_sublevel_finite hℓ R).toFinset
  refine ⟨s, fun t hts n ↦ ?_⟩
  have hs : ∀ x ∈ t, R ≤ free ℓ x := by
    intro x hx
    exact le_of_not_ge fun H ↦ disjoint_left.mp hts hx
      ((Set.Finite.mem_toFinset _).mpr H)
  have h1 := (hd n).2.sum_le_tsum t fun _ _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)
  have h2 := (shift_series (hd n).2 v).sum_le_tsum t
    fun _ _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _)
  have h3 := (shift_series (hd n).1 v).sum_le_tsum t fun _ _ ↦ sq_nonneg _
  rw [tsum_shift (fun x ↦ free ℓ x * u n x ^ 2)] at h2
  rw [tsum_shift (fun x ↦ u n x ^ 2)] at h3
  have h1' := h1.trans (hk n)
  have h2' := h2.trans (hk n)
  have h3' := h3.trans (hm n)
  apply (mul_le_mul_iff_right₀ hR).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ x ∈ t, (free ℓ x * u n x ^ 2 +
          2 * (free ℓ (x + v) * u n (x + v) ^ 2) + 2 * free ℓ v * u n (x + v) ^ 2) := by
      refine sum_le_sum fun x hx ↦ ?_
      have he : free ℓ x ≤ 2 * free ℓ (x + v) + 2 * free ℓ v := by
        simpa using free_sub_le ℓ (x + v) v
      have hy : |u n x * u n (x + v)| ≤ u n x ^ 2 + u n (x + v) ^ 2 := by
        linarith [abs_product_bound (u n x) (u n (x + v)), abs_nonneg (u n x * u n (x + v))]
      have hh := mul_le_mul (hs x hx) hy (abs_nonneg _) (free_nonneg _ _)
      linarith [mul_le_mul_of_nonneg_right he (sq_nonneg (u n (x + v)))]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
      unfold R
      rw [div_mul_cancel₀ _ hε.ne']
      linarith [mul_le_mul_of_nonneg_left h3' (free_nonneg ℓ v)]

theorem corr_limit (hℓ : 0 < ℓ) (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) ≤ C)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (ht : Tendsto u atTop (𝓝 f)) (v : Config N) :
    Tendsto (fun n ↦ corr (u n) (u n) v) atTop (𝓝 (corr f f v)) := by
  have hf := (kinetic_limit hd hm hk ht).1
  have hx := tendsto_pi_nhds.mp ht
  exact series_tight (fun x ↦ (hx x).mul (hx (x + v)))
    (fun n ↦ (hd n).corr_sum (hd n) v) (hf.corr_sum hf v) (corr_tight hℓ hd hm hk v)

theorem mass_limit (hℓ : 0 < ℓ) (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) = 1)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (ht : Tendsto u atTop (𝓝 f)) : mass f = 1 := by
  have h := corr_limit hℓ hd (fun n ↦ (hm n).le) hk ht 0
  simp only [corr_self_zero, hm] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end CoulombBEC
