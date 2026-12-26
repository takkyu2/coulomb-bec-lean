module

public import CoulombBEC.MinMax

/-!
# Parseval identities for the norm and unbounded excitation form
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ f : Amp b.N} {S : Set (Amp b.N)}

theorem Ground.gap_nonneg (h : Ground b ψ) (hs : Family b S) (i : S) :
    0 ≤ form b.side i.val - form b.side ψ := by
  have hi := hs.eigen i
  simpa only [shiftForm_diag, hi.2.2.1, mul_one] using h.nonneg _ hi.1 hi.2.1

theorem Family.mass_le (h : Family b S) (hf : Domain b.side f) (s : Finset S) :
    ∑ i ∈ s, dot i.val f ^ 2 ≤ mass f := by
  rw [← sub_nonneg, ← h.mass_residual s hf]
  exact mass_nonneg _

theorem Ground.energy_le (h : Ground b ψ) (hs : Family b S)
    (hf : Domain b.side f) (hb : Boson f) (s : Finset S) :
    ∑ i ∈ s, (form b.side i.val - form b.side ψ) * dot i.val f ^ 2 ≤
      shiftForm b.side (form b.side ψ) f f := by
  rw [← sub_nonneg, ← hs.energy_residual s hf hb]
  exact h.nonneg _ (hf.sub (hs.domain _ _)) (hb.sub (hs.boson _ _))

theorem Complete.tail (hc : Complete b S) (h : Ground b ψ)
    (hf : Domain b.side f) (hb : Boson f) (M : ℝ) :
    (M - form b.side ψ) * mass (f - project (lowSet hc.1 M) f) ≤
      shiftForm b.side (form b.side ψ) f f := by
  let s := lowSet hc.1 M
  have hd := hf.sub (hc.1.domain s f)
  have hb' := hb.sub (hc.1.boson s f)
  have hmin := hc.min_max M hd hb' (hc.1.residual s hf)
  have hle := hc.1.energy_residual s hf hb (form b.side ψ)
  have hnn : 0 ≤ ∑ i ∈ s, (form b.side i.val - form b.side ψ) * dot i.val f ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (h.gap_nonneg hc.1 i) (sq_nonneg _)
  rw [shiftForm_diag] at hle
  change (M - form b.side ψ) * mass (f - project s f) ≤ _
  linarith only [hmin, hle, hnn]

theorem Complete.parseval (hc : Complete b S) (hf : Domain b.side f) (hb : Boson f) :
    HasSum (fun i : S ↦ dot i.val f ^ 2) (mass f) := by
  obtain ⟨ψ, h⟩ := ground_exists b
  apply hasSum_of_isLUB_of_nonneg _ (fun _ ↦ sq_nonneg _)
  constructor
  · rintro _ ⟨s, rfl⟩
    exact hc.1.mass_le hf s
  intro X hX
  by_contra! hbad
  have hp : 0 < mass f - X := sub_pos.mpr hbad
  let D := shiftForm b.side (form b.side ψ) f f
  let r := (D + 1) / (mass f - X)
  have hr : 0 < r := div_pos (by linarith [show 0 ≤ D from h.nonneg _ hf hb]) hp
  let M := form b.side ψ + r
  have ht := hc.tail h hf hb M
  rw [hc.1.mass_residual _ hf, show M - form b.side ψ = r by unfold M; ring] at ht
  have hl : ∑ i ∈ lowSet hc.1 M, dot i.val f ^ 2 ≤ X := hX ⟨lowSet hc.1 M, rfl⟩
  have he : r * (mass f - X) ≤ D :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) hr.le).trans ht
  rw [show r * (mass f - X) = D + 1 by exact div_mul_cancel₀ _ hp.ne'] at he
  linarith

theorem Family.low_tendsto (hs : Family b S) :
    Tendsto (fun n : ℕ ↦ lowSet hs (n : ℝ)) atTop atTop := by
  classical
  rw [tendsto_atTop]
  intro s
  change ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, i ∈ lowSet hs (n : ℝ)
  rw [eventually_all_finset]
  intro i _
  simp only [mem_lowSet]
  exact tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

theorem Complete.mass_tendsto (hc : Complete b S) (hf : Domain b.side f) (hb : Boson f) :
    Tendsto (fun n : ℕ ↦ mass (project (lowSet hc.1 (n : ℝ)) f)) atTop (𝓝 (mass f)) := by
  have ht : Tendsto (fun s : Finset S ↦ ∑ i ∈ s, dot i.val f ^ 2) atTop (𝓝 (mass f)) :=
    hc.parseval hf hb
  simp_rw [hc.1.project_mass]
  exact ht.comp hc.1.low_tendsto

theorem Complete.project_tendsto (hc : Complete b S) (hf : Domain b.side f) (hb : Boson f) :
    Tendsto (fun n : ℕ ↦ project (lowSet hc.1 (n : ℝ)) f) atTop (𝓝 f) := by
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((hc.mass_tendsto hf hb).const_sub (mass f)).sqrt
  rw [sub_self, Real.sqrt_zero] at ht
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ht
  let s := lowSet hc.1 (n : ℝ)
  change ‖project s f x - f x‖ ≤ Real.sqrt (mass f - mass (project s f))
  rw [Real.norm_eq_abs, abs_sub_comm, hc.1.project_mass, ← hc.1.mass_residual _ hf,
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((hf.sub (hc.1.domain s f)).point_le x)

/-- Spectral expansion of the point-charge form. The reverse inequality uses
lower semicontinuity on finite spectral projections with bounded kinetic energy. -/
theorem Complete.energy_parseval (hc : Complete b S) (h : Ground b ψ)
    (hf : Domain b.side f) (hb : Boson f) :
    HasSum (fun i : S ↦ (form b.side i.val - form b.side ψ) * dot i.val f ^ 2)
      (shiftForm b.side (form b.side ψ) f f) := by
  let E := form b.side ψ
  let c := fun i : S ↦ (form b.side i.val - E) * dot i.val f ^ 2
  have hs : Summable c := summable_of_sum_le
    (fun i ↦ mul_nonneg (h.gap_nonneg hc.1 i) (sq_nonneg _)) (h.energy_le hc.1 hf hb)
  have ht : Tendsto (fun s : Finset S ↦ ∑ i ∈ s, c i) atTop (𝓝 (∑' i, c i)) := hs.hasSum
  have hu : ∑' i, c i ≤ shiftForm b.side E f f := le_of_tendsto' ht (h.energy_le hc.1 hf hb)
  suffices hrev : shiftForm b.side E f f ≤ ∑' i, c i from (hu.antisymm hrev) ▸ hs.hasSum
  let u := fun n : ℕ ↦ project (lowSet hc.1 (n : ℝ)) f
  have hd (n : ℕ) : Domain b.side (u n) := hc.1.domain _ _
  have hm (n : ℕ) : mass (u n) ≤ mass f :=
    (hc.1.project_mass _ _).trans_le (hc.1.mass_le hf _)
  have ht' : Tendsto (fun n ↦ shiftForm b.side E (u n) (u n)) atTop (𝓝 (∑' i, c i)) := by
    simp_rw [u, hc.1.project_energy]
    exact ht.comp hc.1.low_tendsto
  have he : Tendsto (fun n ↦ form b.side (u n)) atTop (𝓝 ((∑' i, c i) + E * mass f)) := by
    have htm : Tendsto (fun n ↦ mass (u n)) atTop (𝓝 (mass f)) := hc.mass_tendsto hf hb
    simpa only [shiftForm_diag, sub_add_cancel] using ht'.add (htm.const_mul E)
  obtain ⟨B, hB⟩ := he.bddAbove_range
  have hk (n : ℕ) : kinetic b.side (u n) ≤ 2 * (B + lowerCost b.side b.N * mass f) := by
    have hbound : form b.side (u n) ≤ B := hB ⟨n, rfl⟩
    linarith [coercive b.side_pos b.num_pos (hd n), kinetic_nonneg b.side (u n),
      mul_le_mul_of_nonneg_left (hm n) (lowerCost_nonneg b.side_pos b.N)]
  rw [shiftForm_diag, sub_le_iff_le_add]
  exact form_lsc b.side_pos hd hm hk (hc.project_tendsto hf hb) he

end CoulombBEC
