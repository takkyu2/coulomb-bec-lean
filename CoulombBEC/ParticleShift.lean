module

public import CoulombBEC.ParticleLength

/-!
# Shifted, multiplied, and differenced tagged vectors
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

def push (b : Box) (r : Site) (p : Vec b) : Vec b :=
  fun i X ↦ p i (X+place i r)

def step (b : Box) (F : FieldFn b.N) (r : Site) : Vec b := fun i ↦ increment i r F
def times (b : Box) (p : Vec b) (F : FieldFn b.N) : Vec b := fun i X ↦ p i X * F X

variable {p q : Vec b}

theorem Valid.plus (hp : Valid b p) (hq : Valid b q) : Valid b (p+q) :=
  fun i ↦ (hp i).add (hq i)

theorem Valid.minus (hp : Valid b p) (hq : Valid b q) : Valid b (p-q) :=
  fun i ↦ (hp i).sub (hq i)

theorem Valid.pushing (hp : Valid b p) (r : Site) : Valid b (push b r p) :=
  fun i ↦ translate_norm (hp i) _

theorem step_lp (hF : MemLp F 2 volume) (r : Site) : Valid b (step b F r) :=
  fun i ↦ increment_lp hF i _

theorem len_push (b : Box) (r : Site) (p : Vec b) : len b (push b r p) = len b p := by
  have he (i : Fin b.N) : waveSize (push b r p i) = waveSize (p i) := by
    rw [waveSize,waveSize,normSq,normSq]
    exact congrArg _ (integral_add_right_eq_self (fun X ↦ ‖p i X‖^2) (place i r))
  simp only [len,he]

theorem len_step (r : Site) : len b (step b F r)^2 = translationCost F r / b.volume :=
  len_sq ..

theorem len_mul {C : ℝ} (hp : ∀ i, Essential (p i) C) (hc : 0 ≤ C) (hq : Valid b q) :
    len b (p*q) ≤ C * len b q := by
  apply le_of_sq_le_sq _ (mul_nonneg hc (len_nn ..))
  rw [len_sq,mul_pow,len_sq,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ b.vol_pos.le
  apply sum_le_sum
  intro i _
  rw [normSq,normSq,← integral_const_mul]
  refine integral_mono_ae (normSq_int ((hp i).lp (hq i))) ((normSq_int (hq i)).const_mul _)
    ((hp i).bound.mono fun X hx ↦ ?_)
  simp only [Pi.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (sq_nonneg _)

end Walk

end CoulombBEC
