module

public import CoulombBEC.Hyperbolic

/-!
# Strict sign theorem for the labelled ground state without a positivity assumption
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open Real

variable {b : Box} {E : ℝ} {f : Torus b.N → ℝ}

theorem Bottom.scale_log (h : Bottom b E) (hf : PositionMin b E (liftR f)) (c : ℝ) :
    ∃ m : ℂ, Integrable (fun x ↦ ‖(arsinh (c * f x) : ℂ) - m‖ ^ 2) ∧
      (∫ x, ‖(arsinh (c * f x) : ℂ) - m‖ ^ 2) ≤ (-E) / mesh b.side ^ 2 := by
  have hc : PositionMin b E (liftR (fun x ↦ c * f x)) := by
    unfold liftR
    simpa only [Complex.ofReal_mul] using hf.mult c
  obtain ⟨hH,hk⟩ := h.log_cost hc
  exact ⟨_, normSq_int (hH.1.sub (memLp_const _)),
    (le_div_iff₀' (pow_pos (mesh_pos b.side_pos) 2)).mpr
      ((fixed_poincare b.side_pos hH).trans hk)⟩

variable {X : Type*} [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)]

theorem level_exists {g : X → ℝ} (hg : ¬ ∀ᵐ x, g x ≤ 0) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < volume.real {x | δ ≤ g x} := by
  by_contra! hh
  have h (n : ℕ) : ∀ᵐ x, g x < 1 / ((n:ℝ) + 1) := by
    rw [ae_iff]
    simp only [not_lt]
    exact (measureReal_eq_zero_iff).mp (le_antisymm (hh _ (by positivity)) measureReal_nonneg)
  apply hg
  filter_upwards [ae_all_iff.mpr h] with x hx
  by_contra! hp
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hp
  exact lt_asymm hn (hx n)

theorem level_cost {g : X → ℝ} {m : ℂ} {s : Set X} {A K : ℝ}
    (hi : Integrable (fun x ↦ ‖(g x : ℂ) - m‖ ^ 2))
    (hk : (∫ x, ‖(g x : ℂ) - m‖ ^ 2) ≤ K) (hA : 0 ≤ A)
    (hs : ∀ x ∈ s, A ≤ |g x - m.re|) :
    A^2 * volume.real s ≤ K := by
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x ↦ sq_nonneg _) hi (A^2)).trans hk)
  refine mul_le_mul_of_nonneg_left (measureReal_mono fun x hx ↦ ?_) (sq_nonneg _)
  apply pow_le_pow_left₀ hA
  exact (hs x hx).trans (Complex.abs_re_le_norm ((g x : ℂ) - m))

theorem sign_of_log_control {g : X → ℝ} {K : ℝ}
    (h : ∀ c : ℝ, ∃ m : ℂ, Integrable (fun x ↦ ‖(arsinh (c * g x) : ℂ) - m‖ ^ 2) ∧
      (∫ x, ‖(arsinh (c * g x) : ℂ) - m‖ ^ 2) ≤ K)
    (hg : ¬ ∀ᵐ x, g x ≤ 0) : ∀ᵐ x, 0 < g x := by
  obtain ⟨δ,hd,hp⟩ := level_exists hg
  by_contra hn
  have hz : 0 < volume.real {x | g x ≤ 0} := by
    rw [ae_iff] at hn
    simp only [not_lt] at hn
    exact lt_of_le_of_ne measureReal_nonneg (Ne.symm (mt (measureReal_eq_zero_iff).mp hn))
  let w := min (volume.real {x | δ ≤ g x}) (volume.real {x | g x ≤ 0})
  have hw : 0 < w := lt_min hp hz
  let A := √(|K| / w + 1)
  have ha : 0 < A := by unfold A; positivity
  have hk : K < A^2 * w := by
    rw [show A = _ from rfl, Real.sq_sqrt (by positivity),add_mul,div_mul_cancel₀ _ hw.ne']
    linarith [le_abs_self K]
  let c := sinh (2*A) / δ
  have hc : 0 ≤ c := div_nonneg (sinh_nonneg_iff.mpr (by positivity)) hd.le
  obtain ⟨m,hi,hu⟩ := h c
  apply (not_le.mpr hk)
  rcases le_total m.re A with hm | hm
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg A)).trans
      (level_cost hi hu ha.le ?_)
    intro x hx
    have he : 2*A ≤ arsinh (c * g x) := by
      calc
        _ = arsinh (sinh (2*A)) := (arsinh_sinh _).symm
        _ ≤ _ := arsinh_strictMono.monotone (by
          simpa only [c,div_mul_cancel₀ _ hd.ne'] using mul_le_mul_of_nonneg_left
            (show δ ≤ g x from hx) hc)
    exact le_trans (by linarith) (le_abs_self _)
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg A)).trans
      (level_cost hi hu ha.le ?_)
    intro x hx
    have he := arsinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hc (show g x ≤ 0 from hx))
    exact le_trans (by linarith) (neg_le_abs _)

/-- Positive on almost every configuration as soon as the positive part is nontrivial. -/
theorem Bottom.positive (h : Bottom b E) (hf : PositionMin b E (liftR f))
    (hp : ¬ ∀ᵐ x, f x ≤ 0) : ∀ᵐ x, 0 < f x :=
  sign_of_log_control (h.scale_log hf) hp

theorem Bottom.zero_average (h : Bottom b E) (hf : PositionMin b E (liftR f))
    (hm : ∫ x, f x = 0) : f =ᵐ[volume] 0 := by
  have hi : Integrable f := by
    have hd : MemLp f 2 volume := by simpa [liftR] using hf.1.1.re
    exact hd.integrable (by norm_num)
  by_cases hn : ∀ᵐ x, f x ≤ 0
  · have hp : 0 ≤ᵐ[volume] -f := hn.mono fun x hx ↦ neg_nonneg.mpr hx
    have hh := (integral_eq_zero_iff_of_nonneg_ae hp hi.neg).mp (by simp [integral_neg,hm])
    filter_upwards [hh] with x hx
    simpa using hx
  · have hp : 0 ≤ᵐ[volume] f := (h.positive hf hn).mono fun x hx ↦ hx.le
    exact (integral_eq_zero_iff_of_nonneg_ae hp hi).mp hm

theorem Bottom.zero_mode (h : Bottom b E) {F : FieldFn b.N} (hf : PositionMin b E F)
    (hm : fc F 0 = 0) : F =ᵐ[volume] 0 := by
  obtain ⟨hr,hi⟩ := h.components hf
  rw [fc_zero] at hm
  have hd := hf.1.1.integrable (by norm_num)
  have hh := h.zero_average hr ((integral_re hd).trans (by rw [hm]; rfl))
  have hj := h.zero_average hi ((integral_im hd).trans (by rw [hm]; rfl))
  filter_upwards [hh,hj] with x hx hy
  exact Complex.ext hx hy

theorem Bottom.vanish (h : Bottom b E) {ψ : Amp b.N} (hf : Minimizes b E ψ)
    (hm : ψ 0 = 0) : ψ = 0 := by
  obtain ⟨F,hF,hc,ha,he⟩ := field_of_domain hf.1
  have hmin : PositionMin b E F := ⟨hF,by rw [he,ha,hf.2]⟩
  have hh := h.zero_mode hmin (by rw [hc]; simp [embed,hm])
  have h0 := fc_congr hh
  rw [hc] at h0
  ext k
  simpa [embed,fc] using congrFun h0 k

end CoulombBEC
