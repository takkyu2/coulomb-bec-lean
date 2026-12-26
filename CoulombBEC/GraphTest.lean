module

public import CoulombBEC.ProductForms

/-!
# Testing the strong equation in a first or second commutator
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ E E' : ℝ} {f g : Amp N} {U V Z W Y : FieldFn N}
    {a c : Axis N}

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

def Solves (E : ℝ) (W : FieldFn N) := ∀ᵐ x, A.trace x + W x * A.val x = (E:ℂ)*A.val x

variable {A B}

theorem Solves.lp (h : A.Solves E W) : MemLp (W * A.val) 2 volume := by
  refine (memLp_congr_ae ?_).mp ((A.base.lp.const_mul (E:ℂ)).sub A.laplace.lp)
  exact h.mono fun x hx ↦ (eq_sub_of_add_eq' hx).symm

theorem Solves.right (h : A.Solves E W) (hu : BoundedWave U) (hy : MemLp Y 2 volume) :
    testPair U Y A.trace + testPair U Y (W*A.val) = (E:ℂ)*testPair U Y A.val := by
  rw [testPair_apply,testPair_apply,testPair_apply,← integral_const_mul]
  erw [← integral_add ((conjugate_lp hy).integrable_mul (hu.lp A.laplace.lp))
    ((conjugate_lp hy).integrable_mul (hu.lp h.lp))]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [Pi.mul_apply]
  rw [← mul_add,← mul_add,hx]
  ring

theorem Solves.left (h : A.Solves E W) (hu : BoundedWave U) (hy : MemLp Y 2 volume) :
    testPair U A.trace Y + testPair U (W*A.val) Y = (E:ℂ)*testPair U A.val Y := by
  rw [testPair_apply,testPair_apply,testPair_apply,← integral_const_mul]
  erw [← integral_add ((conjugate_lp A.laplace.lp).integrable_mul (hu.lp hy))
    ((conjugate_lp h.lp).integrable_mul (hu.lp hy))]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [Pi.mul_apply]
  rw [← add_mul,← map_add,hx,map_mul,Complex.conj_ofReal,mul_assoc]

theorem Solves.first (ha : A.Solves E W) (hb : B.Solves E' W) (hu : AxisJet ℓ a U V) :
    ((E'-E:ℝ):ℂ) * A.flux B a U = A.firstForm B a U V B.trace A.trace +
      A.firstForm B a U V (W*B.val) (W*A.val) := by
  rw [Complex.ofReal_sub,flux,firstForm,firstForm]
  linear_combination -2 * hb.left hu.val (A.first a).lp + 2 * ha.right hu.val (B.first a).lp -
    hb.left hu.coeff A.base.lp - ha.right hu.coeff B.base.lp +
    ((E':ℂ)+(E:ℂ))*hu.by_parts (B.diff a) (A.diff a)

theorem Solves.second (ha : A.Solves E W) (hb : B.Solves E' W)
    (hu : AxisJet ℓ a U V) (hv : AxisJet ℓ c U Z) :
    ((E'-E:ℝ):ℂ) * testPair U (B.D a) (A.D c) = A.secondForm B a c U V Z B.trace A.trace +
      A.secondForm B a c U V Z (W*B.val) (W*A.val) := by
  rw [Complex.ofReal_sub,secondForm,secondForm]
  linear_combination -(hb.left hu.val (A.second c a).lp) - hb.left hu.coeff (A.first c).lp +
    ha.right hu.val (B.second a c).lp - ha.right hv.coeff (B.first a).lp +
    (E':ℂ) * hu.by_parts (B.diff a) (A.diff2 c a) +
    (E:ℂ) * hv.by_parts (B.diff2 a c) (A.diff c)

end WaveFrame

end CoulombBEC
