module

public import CoulombBEC.Locality

/-!
# Splitting and scaling unrestricted position minima
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

variable {b : Box} {E : ℝ} {F G H : FieldFn b.N}

theorem Bottom.split (h : Bottom b E) (hf : PositionMin b E F)
    (hG : MemLp G 2 volume) (hH : MemLp H 2 volume)
    (hc : ∀ x y, ‖G x - G y‖ ^ 2 + ‖H x - H y‖ ^ 2 ≤ ‖F x - F y‖ ^ 2)
    (ha : ∀ x, ‖F x‖ ^ 2 = ‖G x‖ ^ 2 + ‖H x‖ ^ 2) :
    PositionMin b E G ∧ PositionMin b E H := by
  obtain ⟨hg,hh,hk⟩ := contraction hf.1 hG hH hc
  have hv := potential_split b.side_pos hf.1 hg hh ha
  have hm : normSq F = normSq G + normSq H := by
    simp only [normSq,ha]
    exact integral_add (normSq_int hG) (normSq_int hH)
  have he := hf.2
  rw [hm,mul_add,positionForm,hv] at he
  have hg' := h.position hg
  have hh' := h.position hh
  unfold positionForm at hg' hh'
  exact ⟨⟨hg,by unfold positionForm; linarith⟩,⟨hh,by unfold positionForm; linarith⟩⟩

abbrev liftR {N : ℕ} (f : Torus N → ℝ) : FieldFn N := fun x ↦ ↑(f x)

@[simp] theorem norm_liftR {N : ℕ} (f : Torus N → ℝ) (x : Torus N) :
    ‖liftR f x‖ ^ 2 = (f x) ^ 2 := by simp [liftR]

theorem Bottom.components (h : Bottom b E) (hf : PositionMin b E F) :
    PositionMin b E (liftR (fun x ↦ (F x).re)) ∧
    PositionMin b E (liftR (fun x ↦ (F x).im)) := by
  refine h.split hf hf.1.1.re.ofReal hf.1.1.im.ofReal ?_ (fun x ↦ ?_)
  · intro x y
    simp [liftR,← Complex.ofReal_sub, complex_sq_re_im]
  · simp [complex_sq_re_im]

theorem Bottom.signs (h : Bottom b E) {f : Torus b.N → ℝ}
    (hf : PositionMin b E (liftR f)) :
    PositionMin b E (liftR (fun x ↦ max (f x) 0)) ∧
    PositionMin b E (liftR (fun x ↦ max (-f x) 0)) := by
  have hl : MemLp f 2 volume := by
    simpa [liftR] using hf.1.1.re
  refine h.split hf hl.pos_part.ofReal hl.neg.pos_part.ofReal ?_ ?_
  · intro x y
    simp only [liftR,← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,sq_abs]
    rcases le_total 0 (f x) with hx | hx <;> rcases le_total 0 (f y) with hy | hy <;>
      simp [hx,hy] <;> nlinarith
  · intro x
    rcases le_total 0 (f x) with hx | hx <;> simp [hx]

theorem PositionMin.mult (hf : PositionMin b E F) (c : ℝ) :
    PositionMin b E (fun x ↦ (c : ℂ) * F x) := by
  let G := fun x ↦ (c : ℂ) * F x
  have hg (k : Config b.N) : fc G k = c * fc F k := by
    simp only [fc, G, mul_left_comm _ (c : ℂ), integral_const_mul]
  have hu : FiniteEnergy b.side G := by
    refine ⟨hf.1.1.const_mul _,?_⟩
    convert hf.1.2.mul_left (c ^ 2) using 1
    ext k
    rw [hg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,sq_abs]
    ring
  have hr : realPart (fc G) = c • realPart (fc F) := by ext; simp [realPart,hg]
  have hi : imagPart (fc G) = c • imagPart (fc F) := by ext; simp [imagPart,hg]
  refine ⟨hu,?_⟩
  have he := hf.2
  rw [hf.1.mass_eq,hf.1.form_eq,complexForm,complexMass] at he
  rw [hu.mass_eq,hu.form_eq,complexForm,complexMass,hr,hi,form_scale,form_scale,mass_scale,mass_scale]
  linear_combination c^2 * he

end CoulombBEC
