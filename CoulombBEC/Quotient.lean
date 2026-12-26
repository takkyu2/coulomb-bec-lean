module

public import CoulombBEC.WeakDerivative

/-!
# A quotient rule with a bounded ratio and no lower bound on the denominator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {L : ShiftLine N} {F G H U : FieldFn N}
    {A B : ℝ → FieldFn N}
variable {P Q : FieldFn N} {C : ℝ}

theorem Essential.constant (N : ℕ) (a : ℂ) : Essential (fun _ : Torus N ↦ a) ‖a‖ :=
  ⟨aestronglyMeasurable_const,ae_of_all _ fun _ ↦ le_rfl⟩

theorem Derivative.shear (hf : Derivative L F P) (hg : Derivative L G Q) (a : ℂ) :
    Derivative L (fun X ↦ F X + a*G X) (fun X ↦ P X + a*Q X) := by
  refine ⟨hf.1.add (hg.1.const_mul a),?_⟩
  refine (hf.2.add (hg.2.mul (Essential.constant N a))).congr ?_ EventuallyEq.rfl
  intro t
  exact ae_of_all _ fun X ↦ by dsimp only [stepQuot]; ring

theorem Derivative.quadratic (hf : Derivative L F P) (hg : Derivative L G Q)
    (hu : Essential U C) (he : ∀ᵐ X, U X * F X = G X) :
    Derivative L (fun X ↦ U X * G X)
      (fun X ↦ U X * Q X + U X * Q X - U X * (U X * P X)) := by
  refine ⟨hu.lp hg.1,?_⟩
  have hh := ((hg.2.mul hu).add (hg.2.mul_translate hu L)).sub
    ((hf.2.mul hu).mul_translate hu L)
  refine hh.congr ?_ EventuallyEq.rfl
  intro t
  let y := L.shift t
  have hp : ∀ᵐ X, U (X+y) * F (X+y) = G (X+y) :=
    (measurePreserving_add_right volume y).quasiMeasurePreserving.ae he
  filter_upwards [he,hp] with X hx hy
  dsimp only [stepQuot]
  dsimp only [y] at hy
  rw [← hx,← hy]
  ring

theorem tilt_size {f g : ℂ} (hf : conj f = f) (hg : conj g = -g) (t : ℝ) :
    ‖f + (t:ℂ)*g‖^2 = ‖f‖^2 + t^2 * ‖g‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.sq_norm,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.normSq_eq_conj_mul_self,map_add,map_mul,Complex.conj_ofReal,hf,hg]
  ring

def tilt (F G : FieldFn N) (t : ℝ) : FieldFn N := fun X ↦ F X + (t:ℂ)*G X

def quotientField (F G : FieldFn N) (t : ℝ) : FieldFn N := fun X ↦ G X / tilt F G t X

end CoulombBEC
