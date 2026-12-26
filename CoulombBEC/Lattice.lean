module

public import CoulombBEC.Cells

/-!
# Uniform bounds and the continuum limit of the finite-box profile

A single integrable envelope dominates every reciprocal-lattice sample. Thus we
can remove finite momentum cutoffs and pass to the thermodynamic limit, including
sequences with no relation between the ultraviolet cutoff and box side.
-/

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Set Topology

namespace CoulombBEC

variable {a ℓ r R : ℝ} {F : ℝ → ℝ}

theorem envelope_compare (hr : 0 < r) (hR : 0 < R) (h : R ≤ 3 * r) :
    envelope r ≤ 81 * envelope R := by
  have h2 : R ^ 2 ≤ 9 * r ^ 2 := by
    nlinarith [pow_le_pow_left₀ hR.le h 2]
  have h4 : R ^ 4 ≤ 81 * r ^ 4 := by
    nlinarith [pow_le_pow_left₀ hR.le h 4]
  have hp : plasma R ≤ 9 * plasma r := by
    have := plasma_pos r
    nlinarith [plasma_sq R, plasma_sq r, plasma_pos R,
      sq_nonneg (9 * plasma r - plasma R)]
  have hd : R ^ 2 * plasma R ≤ 81 * (r ^ 2 * plasma r) := by
    calc
      _ ≤ (9 * r ^ 2) * (9 * plasma r) :=
        mul_le_mul h2 hp (plasma_pos R).le (by positivity)
      _ = _ := by ring
  unfold envelope
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (mul_pos (by positivity) (plasma_pos r))
    (mul_pos (by positivity) (plasma_pos R)), one_mul]
  exact hd

theorem sample_bound (ha : 0 < a) (h : ∀ t, |F t| ≤ envelope t) (x : Space) :
    ‖sample a F x‖ ≤ 81 * envelope ‖x‖ := by
  rw [Real.norm_eq_abs]
  refine (h _).trans ?_
  by_cases hk : index a x = 0
  · rw [hk, point_zero, norm_zero, envelope_zero]
    exact mul_nonneg (by norm_num) (envelope_nonneg _)
  have hx : x ≠ 0 := by
    rintro rfl
    exact hk (by ext; simp [index])
  exact envelope_compare (ha.trans_le (mesh_le_norm ha hk)) (norm_pos_iff.mpr hx) (cube_norm ha hk)

theorem sample_integrable (ha : 0 < a) (h : ∀ t, |F t| ≤ envelope t) :
    Integrable (sample a F) volume :=
  (envelope_integrable.const_mul 81).mono' (sample_measurable _ _).aestronglyMeasurable
    (Eventually.of_forall (sample_bound ha h))

theorem profile_hasSum (hℓ : 0 < ℓ) (h : ∀ t, |F t| ≤ envelope t) :
    HasSum (fun k : Wave ↦ F (radius ℓ k))
      ((∫ x : Space, sample (mesh ℓ) F x) / (mesh ℓ) ^ 3) := by
  have ha := mesh_pos hℓ
  have hsum := (cube_hasSum ha (sample_integrable ha h)).div_const (mesh ℓ ^ 3)
  convert hsum using 1
  ext k
  unfold radius
  field_simp

theorem profile_formula (hℓ : 0 < ℓ) (h : ∀ t, |F t| ≤ envelope t) :
    (∑' k : Wave, F (radius ℓ k)) / ℓ ^ 3 =
      (∫ x : Space, sample (mesh ℓ) F x) / (2 * π) ^ 3 := by
  rw [(profile_hasSum hℓ h).tsum_eq]
  unfold mesh
  field_simp

theorem bog_dom : ∀ r, |bog r| ≤ envelope r :=
  fun r ↦ (abs_of_nonneg (bog_nonneg r)).trans_le (bog_le r)

theorem reference_hasSum (hℓ : 0 < ℓ) : HasSum (reference ℓ) (ℓ ^ 3 * boxSum ℓ) := by
  unfold boxSum
  rw [mul_div_cancel₀ _ (pow_ne_zero _ hℓ.ne')]
  exact (profile_hasSum hℓ bog_dom).summable.hasSum

theorem reference_weighted_summable (hℓ : 0 < ℓ) :
    Summable (fun k ↦ (1 + energy ℓ k) * reference ℓ k) := by
  refine (profile_hasSum hℓ (F := fun r ↦ (1 + r ^ 2) * bog r) ?_).summable
  intro r
  rw [abs_of_nonneg (mul_nonneg (by positivity) (bog_nonneg r))]
  exact weighted_bog_le r

theorem uniform_profile (hℓ : 0 < ℓ) (h : ∀ t, |F t| ≤ envelope t) :
    (∑' k : Wave, F (radius ℓ k)) / ℓ ^ 3 ≤ 972 * depletionConstant := by
  rw [profile_formula hℓ h]
  have hi := envelope_integrable.const_mul 81
  have hb : ∫ x : Space, sample (mesh ℓ) F x ≤ ∫ x : Space, 81 * envelope ‖x‖ :=
    integral_mono (sample_integrable (mesh_pos hℓ) h) hi fun x ↦
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using sample_bound (mesh_pos hℓ) h x)
  rw [integral_const_mul, envelope_integral] at hb
  refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (2 * π) ^ 3)).trans_eq ?_
  rw [depletionConstant, show (5 / 2 : ℝ) = (↑(2 : ℕ) : ℝ) + 1 / 2 by norm_num,
    Real.rpow_add pi_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  field_simp
  ring

theorem boxSum_bound (hℓ : 0 < ℓ) : 0 ≤ boxSum ℓ ∧ boxSum ℓ ≤ 972 * depletionConstant :=
  ⟨div_nonneg (tsum_nonneg fun _ ↦ bog_nonneg _) (by positivity), uniform_profile hℓ bog_dom⟩

theorem sample_bog_tendsto (x : Space) :
    Tendsto (fun ℓ ↦ sample (mesh ℓ) bog x) atTop (𝓝 (bog ‖x‖)) := by
  by_cases hx : x = 0
  · subst x
    have h0 : ∀ a, index a 0 = 0 := fun a ↦ by ext; simp [index]
    simp [sample, h0]
  exact (bog_continuousAt (norm_ne_zero_iff.mpr hx)).tendsto.comp (cube_approx x)

/-- The actual finite-volume *discrete* sums, including all nonzero modes,
converge to the Gamma expression as the real side tends to infinity. -/
theorem boxSum_limit : Tendsto boxSum atTop (𝓝 depletionConstant) := by
  have hi := tendsto_integral_filter_of_dominated_convergence
    (F := fun ℓ ↦ sample (mesh ℓ) bog) (f := fun x : Space ↦ bog ‖x‖)
    (fun x : Space ↦ 81 * envelope ‖x‖)
    (Eventually.of_forall fun _ ↦ (sample_measurable _ _).aestronglyMeasurable)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hℓ ↦
      Eventually.of_forall (sample_bound (mesh_pos hℓ) bog_dom))
    (envelope_integrable.const_mul 81) (Eventually.of_forall sample_bog_tendsto)
  rw [← continuum_depletion]
  refine (hi.div_const ((2 * π) ^ 3)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
  exact (profile_formula hℓ bog_dom).symm

end CoulombBEC
