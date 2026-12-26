module

public import CoulombBEC.Displacement

/-!
# Transport of tagged fields by real Fourier multipliers
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {f : Amp N} {G : FieldFn N}

def cosineShift (r : Site) (i : Fin N) (f : Amp N) : Amp N :=
  fun x ↦ (waveFn (x i) r).re * f x

def movingMismatch (t : Finset Wave) (c : Wave → ℝ) (G : FieldFn N) (i : Fin N) (r : Site) :
    FieldFn N := fun X ↦ translateAt i r (fieldValue t c i) X * increment i r G X

theorem fc_scalar (a : ℂ) (G : FieldFn N) (x : Config N) :
    fc (fun X ↦ a * G X) x = a * fc G x := by
  simp only [fc,mul_left_comm _ a,integral_const_mul]

theorem RealWave.mismatch (h : RealWave G f) (t : Finset Wave) (c : Wave → ℝ)
    (i : Fin N) (r : Site) :
    MemLp (movingMismatch t c G i r) 2 volume ∧
    ∀ x, (fc (movingMismatch t c G i r) x).re =
      cosineShift r i (taggedField t c f i) x - taggedField t (cosinePart r c) f i x -
        (diagonalShift t c r).re * f x := by
  have hc := h.tagged t (cosinePart r c) i
  have hs := h.tagged t (sinePart r c) i
  have he : movingMismatch t c G i r =
      (fun X ↦ fieldValue t c i (X+place i r) * G (X+place i r) -
        ((fieldValue t (cosinePart r c) i X * G X +
          Complex.I * (fieldValue t (sinePart r c) i X * G X)) +
          diagonalShift t c r * G X)) := by
    funext X
    simp only [movingMismatch,translateAt,increment,field_shift]
    ring
  rw [he]
  have h1 := translate_norm (h.tagged t c i).lp (place i r)
  have h2 := hs.lp.const_mul Complex.I
  have h3 := h.lp.const_mul (diagonalShift t c r)
  refine ⟨h1.sub ((hc.lp.add h2).add h3),fun x ↦ ?_⟩
  erw [fc_sub h1 ((hc.lp.add h2).add h3),
    fc_translate (fun X ↦ fieldValue t c i X * G X) (place i r),
    fc_add (hc.lp.add h2) h3,fc_add hc.lp h2,fc_scalar,fc_scalar,
    character_place,(h.tagged t c i).formula,hc.formula,hs.formula,h.formula]
  simp [cosineShift]
  ring

theorem real_sq_norm (z : ℂ) : z.re^2 ≤ ‖z‖^2 := by
  rw [complex_sq_re_im]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem Domain.cosine {ℓ : ℝ} (hf : Domain ℓ f) (r : Site) (i : Fin N) :
    Domain ℓ (cosineShift r i f) := by
  apply hf.multiplier (L := 1)
  intro x
  exact (Complex.abs_re_le_norm _).trans_eq (wave_norm _ _)

theorem RealWave.mismatch_mass {ℓ : ℝ} (h : RealWave G f) (hf : Domain ℓ f)
    (t : Finset Wave) (c : Wave → ℝ) (i : Fin N) (r : Site) :
    mass (cosineShift r i (taggedField t c f i) - taggedField t (cosinePart r c) f i) ≤
    2 * (normSq (movingMismatch t c G i r) + ‖diagonalShift t c r‖^2 * mass f) := by
  obtain ⟨hm,he⟩ := h.mismatch t c i r
  have hu := Domain.sub ((hf.tagged t c i).cosine r i) (hf.tagged t (cosinePart r c) i)
  refine hasSum_le (fun x ↦ ?_) hu.1.hasSum (((fourier_mass hm).add
    (hf.1.hasSum.mul_left (‖diagonalShift t c r‖^2))).mul_left 2)
  rw [Pi.sub_apply]
  have hx := sq_sum_bound (fc (movingMismatch t c G i r) x).re
    ((diagonalShift t c r).re * f x)
  rw [mul_pow] at hx
  have ha := hx.trans (mul_le_mul_of_nonneg_left (add_le_add (real_sq_norm _)
    (mul_le_mul_of_nonneg_right (real_sq_norm _) (sq_nonneg _))) zero_le_two)
  rw [he,sub_add_cancel] at ha
  exact ha

end CoulombBEC
