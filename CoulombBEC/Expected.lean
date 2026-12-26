module

public import CoulombBEC.Observable
public import CoulombBEC.Position

/-!
# The squared position wave as a positive functional on continuous observables
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F U V : FieldFn N} {x y : Torus N → ℝ}

/-- The integral of a scalar function against the squared many-body wave. -/
def expect (F : FieldFn N) (x : Torus N → ℝ) := ∫ X, x X * ‖F X‖^2

variable (hF : MemLp F 2 volume)
include hF

theorem expect_int (hx : Continuous x) : Integrable (fun X ↦ x X * ‖F X‖^2) := by
  obtain ⟨C,hc⟩ := isCompact_univ.bddAbove_image hx.norm.continuousOn
  exact Integrable.bdd_mul (c := C) (normSq_int hF) hx.aestronglyMeasurable
    (ae_of_all _ fun X ↦ hc (Set.mem_image_of_mem _ (Set.mem_univ X)))

theorem expect_mono (hx : Continuous x) (hy : Continuous y) (hxy : ∀ X, x X ≤ y X) :
    expect F x ≤ expect F y :=
  integral_mono (expect_int hF hx) (expect_int hF hy)
    (fun X ↦ mul_le_mul_of_nonneg_right (hxy X) (sq_nonneg _))

theorem expect_add (hx : Continuous x) (hy : Continuous y) :
    expect F (fun X ↦ x X + y X) = expect F x + expect F y := by
  simp only [expect,add_mul]
  exact integral_add (expect_int hF hx) (expect_int hF hy)

theorem expect_sub (hx : Continuous x) (hy : Continuous y) :
    expect F (fun X ↦ x X - y X) = expect F x - expect F y := by
  simp only [expect,sub_mul]
  exact integral_sub (expect_int hF hx) (expect_int hF hy)

theorem expect_sum {ι : Type*} (s : Finset ι) {f : ι → Torus N → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    expect F (fun X ↦ ∑ i ∈ s, f i X) = ∑ i ∈ s, expect F (f i) := by
  simp only [expect,sum_mul]
  exact integral_finsetSum s fun i hi ↦ expect_int hF (hf i hi)

omit hF

theorem expect_scale (F : FieldFn N) (r : ℝ) (x : Torus N → ℝ) :
    expect F (fun X ↦ r * x X) = r * expect F x := by
  simp only [expect,mul_assoc,integral_const_mul]

theorem expect_const (F : FieldFn N) (r : ℝ) :
    expect F (fun _ ↦ r) = r * normSq F := integral_const_mul _ _

theorem expect_nonneg (F : FieldFn N) (hx : ∀ X, 0 ≤ x X) :
    0 ≤ expect F x := integral_nonneg fun X ↦ mul_nonneg (hx X) (sq_nonneg _)

def pairing (F U V : FieldFn N) :=
  expect F (fun X ↦ (conj (U X) * V X).re)

theorem pairing_self (F U : FieldFn N) :
    pairing F U U = expect F (fun X ↦ ‖U X‖^2) := by
  simp only [pairing,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem pairing_swap (F U V : FieldFn N) : pairing F U V = pairing F V U := by
  simp [pairing,Complex.mul_re,mul_comm]

theorem pairing_scale (F U V : FieldFn N) (r : ℝ) :
    pairing F U (fun X ↦ (r:ℂ)*V X) = r * pairing F U V := by
  simp only [pairing,← expect_scale,mul_left_comm _ (r:ℂ),Complex.re_ofReal_mul]

theorem pairing_add (hF : MemLp F 2 volume) (hU : Continuous U) (hV : Continuous V)
    {W : FieldFn N} (hW : Continuous W) :
    pairing F U (fun X ↦ V X + W X) = pairing F U V + pairing F U W := by
  simp only [pairing,mul_add,Complex.add_re]
  have hC : Continuous (fun X ↦ conj (U X)) := hU.star
  exact expect_add hF (Complex.continuous_re.comp (hC.mul hV))
    (Complex.continuous_re.comp (hC.mul hW))

end CoulombBEC
