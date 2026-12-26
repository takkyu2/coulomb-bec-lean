module

public import CoulombBEC.Compact

/-!
# Existence of a canonical variational ground state

The convergence statement for interaction energies permits a changing state
and a changing Fourier multiplier. No uniqueness, positivity improving theorem,
or existence of an eigenbasis is assumed.
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ B C : ℝ} {u : ℕ → Amp N} {f : Amp N}

theorem pairs_limit (hℓ : 0 < ℓ) (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) ≤ C)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (ht : Tendsto u atTop (𝓝 f)) (p : Wave) :
    Tendsto (fun n ↦ pairs (u n) (u n) p) atTop (𝓝 (pairs f f p)) := by
  unfold pairs
  refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h]
  simpa only [ite_eq_right h] using corr_limit hℓ hd hm hk ht (transfer i j p)

theorem interaction_limit (hℓ : 0 < ℓ)
    (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) ≤ C)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (ht : Tendsto u atTop (𝓝 f))
    {v : ℕ → Wave → ℝ} {w : Wave → ℝ}
    (hv : ∀ n p, |v n p| ≤ green ℓ p)
    (hw : ∀ p, Tendsto (fun n ↦ v n p) atTop (𝓝 (w p))) :
    Tendsto (fun n ↦ interaction (v n) (u n) (u n)) atTop (𝓝 (interaction w f f)) := by
  have hf := (kinetic_limit hd hm hk ht).1
  have hw' : ∀ p, |w p| ≤ green ℓ p := fun p ↦ le_of_tendsto' (hw p).abs (fun n ↦ hv n p)
  refine Tendsto.div_const (series_tight (fun p ↦ (hw p).mul (pairs_limit hℓ hd hm hk ht p))
    (fun n ↦ interaction_summable hℓ (hd n) (hd n) (hv n))
    (interaction_summable hℓ hf hf hw') ?_) _
  intro ε hε
  have hlim := (tendsto_const_nhds (x := (N : ℝ) * rowConstant ℓ * (N * C + B))).div_atTop
    (tendsto_id (α := ℝ))
  obtain ⟨K, hK, hK'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  refine ⟨retained hℓ K, fun t hs n ↦ ?_⟩
  refine (bounded_tail hℓ hK (hd n) (hd n) (hv n) t
    (fun p hp ↦ disjoint_left.mp hs hp)).trans ?_
  have hb : cost ℓ (u n) ≤ N * C + B := by
    exact add_le_add (mul_le_mul_of_nonneg_left (hm n) (Nat.cast_nonneg _)) (hk n)
  have hc : 0 ≤ (N : ℝ) * (rowConstant ℓ / K) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (rowConstant_pos hℓ).le hK.le)
  calc
    _ ≤ (N : ℝ) * (rowConstant ℓ / K) * ((N * C + B) + (N * C + B)) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hb hb) hc) (by norm_num)
    _ = (N : ℝ) * rowConstant ℓ * (N * C + B) / K := by ring
    _ ≤ ε := le_of_lt hK'

theorem kinetic_lsc (hd : ∀ n, Domain ℓ (u n)) (ht : Tendsto u atTop (𝓝 f))
    {T : ℝ} (hT : Tendsto (fun n ↦ kinetic ℓ (u n)) atTop (𝓝 T)) :
    kinetic ℓ f ≤ T := by
  apply Real.tsum_le_of_sum_le (fun _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _))
  intro s
  have hx := tendsto_pi_nhds.mp ht
  exact le_of_tendsto_of_tendsto'
    (tendsto_finsetSum s fun x _ ↦ ((hx x).pow 2).const_mul (free ℓ x)) hT
    (fun n ↦ (hd n).2.sum_le_tsum s fun _ _ ↦ mul_nonneg (free_nonneg _ _) (sq_nonneg _))

theorem form_lsc (hℓ : 0 < ℓ) (hd : ∀ n, Domain ℓ (u n)) (hm : ∀ n, mass (u n) ≤ C)
    (hk : ∀ n, kinetic ℓ (u n) ≤ B) (ht : Tendsto u atTop (𝓝 f))
    {E : ℝ} (he : Tendsto (fun n ↦ form ℓ (u n)) atTop (𝓝 E)) :
    form ℓ f ≤ E := by
  have hv := interaction_limit hℓ hd hm hk ht (v := fun _ ↦ green ℓ)
    (w := green ℓ) (fun _ ↦ abs_green_le _) (fun _ ↦ tendsto_const_nhds)
  rw [form, ← le_sub_iff_add_le]
  apply kinetic_lsc hd ht
  simpa only [form, add_sub_cancel_right] using he.sub hv

theorem boson_limit (hb : ∀ n, Boson (u n)) (ht : Tendsto u atTop (𝓝 f)) : Boson f := by
  have hx := tendsto_pi_nhds.mp ht
  intro σ x
  exact tendsto_nhds_unique ((hx (x ∘ σ)).congr fun n ↦ hb n σ x) (hx x)

theorem mass_scale (f : Amp N) (a : ℝ) : mass (a • f) = a ^ 2 * mass f := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, tsum_mul_left]

theorem kinetic_scale (ℓ : ℝ) (f : Amp N) (a : ℝ) :
    kinetic ℓ (a • f) = a ^ 2 * kinetic ℓ f := by
  rw [kinetic, kinetic, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem interaction_scale (v : Wave → ℝ) (f : Amp N) (a : ℝ) :
    interaction v (a • f) (a • f) = a ^ 2 * interaction v f f := by
  unfold interaction
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun p ↦ ?_
  rw [mul_left_comm]
  apply congrArg (v p * ·)
  rw [pairs, pairs, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split
  · simp
  rw [corr, corr, ← tsum_mul_left]
  exact tsum_congr fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem form_scale (ℓ : ℝ) (f : Amp N) (a : ℝ) :
    form ℓ (a • f) = a ^ 2 * form ℓ f := by
  rw [form, form, kinetic_scale, interaction_scale, mul_add]

theorem Boson.scalar (hf : Boson f) (a : ℝ) : Boson (a • f) :=
  fun σ x ↦ by simp [hf σ x]

theorem Boson.add {g : Amp N} (hf : Boson f) (hg : Boson g) : Boson (f + g) :=
  fun σ x ↦ by simp [hf σ x, hg σ x]

def trialValues (b : Box) :=
  {e : ℝ | ∃ ψ : Amp b.N, Domain b.side ψ ∧ Boson ψ ∧ mass ψ = 1 ∧ form b.side ψ = e}

theorem trialValues_nonempty (b : Box) : (trialValues b).Nonempty :=
  ⟨0, flat b.N, flat_domain _ _, flat_boson _, mass_flat _, flat_form _ _⟩

theorem rayleigh (b : Box) (φ : Amp b.N) (hd : Domain b.side φ) (hb : Boson φ) :
    sInf (trialValues b) * mass φ ≤ form b.side φ := by
  by_cases hφ : φ = 0
  · subst φ
    have h0 : form b.side (0 : Amp b.N) = 0 := by
      simpa using form_scale b.side (flat b.N) 0
    simp [mass, h0]
  have hp := hd.mass_pos hφ
  let a := (Real.sqrt (mass φ))⁻¹
  have ha : a ^ 2 = (mass φ)⁻¹ := by rw [show a = _ from rfl, inv_pow, Real.sq_sqrt hp.le]
  have hm : mass (a • φ) = 1 := by rw [mass_scale, ha, inv_mul_cancel₀ hp.ne']
  have hmem : form b.side (a • φ) ∈ trialValues b :=
    ⟨_, hd.scalar a, hb.scalar a, hm, rfl⟩
  have h := csInf_le (form_bddBelow b) hmem
  rw [form_scale, ha, inv_mul_eq_div] at h
  exact (le_div_iff₀ hp).mp h

/-- For every admissible canonical box the set of minimizers is nonempty. -/
theorem ground_exists (b : Box) : ∃ ψ, Ground b ψ := by
  obtain ⟨e, he, he', hm⟩ := exists_seq_tendsto_sInf (trialValues_nonempty b) (form_bddBelow b)
  change ∀ n, ∃ ψ : Amp b.N, Domain b.side ψ ∧ Boson ψ ∧ mass ψ = 1 ∧
    form b.side ψ = e n at hm
  choose u hd hb hmass hform using hm
  let B := 2 * (e 0 + lowerCost b.side b.N)
  have hk (n : ℕ) : kinetic b.side (u n) ≤ B := by
    have h := coercive b.side_pos b.num_pos (hd n)
    rw [hmass n, hform n] at h
    unfold B
    linarith [he (Nat.zero_le n), kinetic_nonneg b.side (u n)]
  obtain ⟨f, σ, hσ, ht⟩ := point_subseq hd hmass
  have hn := mass_limit b.side_pos (fun n ↦ hd (σ n)) (fun n ↦ hmass (σ n))
    (fun n ↦ hk (σ n)) ht
  have hf := (kinetic_limit (fun n ↦ hd (σ n)) (fun n ↦ (hmass (σ n)).le)
    (fun n ↦ hk (σ n)) ht).1
  have hbf := boson_limit (fun n ↦ hb (σ n)) ht
  have hE : form b.side f ≤ sInf (trialValues b) := by
    apply form_lsc b.side_pos (fun n ↦ hd (σ n)) (fun n ↦ (hmass (σ n)).le)
      (fun n ↦ hk (σ n)) ht
    simpa only [Function.comp_def, hform] using he'.comp hσ.tendsto_atTop
  exact ⟨f, hf, hbf, hn, fun φ hφ hbos ↦
    (mul_le_mul_of_nonneg_right hE (mass_nonneg _)).trans (rayleigh b φ hφ hbos)⟩

end CoulombBEC
