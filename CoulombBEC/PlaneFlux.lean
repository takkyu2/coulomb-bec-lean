module

public import CoulombBEC.PlaneExpansion

/-!
# Pairing the plane wave with derivatives of a smooth potential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {f g : Amp N} {W : FieldFn N} {T : Axis N → FieldFn N}

theorem testPair_sum {ι : Type*} {s : Finset ι} {F : ι → FieldFn N} {X Y : FieldFn N}
    (hf : ∀ i ∈ s, BoundedWave (F i)) (hx : MemLp X 2 volume) (hy : MemLp Y 2 volume) :
    testPair (∑ i ∈ s, F i) X Y = ∑ i ∈ s, testPair (F i) X Y := by
  simp only [testPair_apply,Finset.sum_apply,sum_mul,mul_sum]
  exact integral_finsetSum s fun i hi ↦ (conjugate_lp hx).integrable_mul ((hf i hi).lp hy)

def planeScalar (ℓ : ℝ) (p : Wave) (T : Axis N → FieldFn N) : FieldFn N :=
  (-2:ℂ) • ∑ i, ∑ a,
    (component ℓ (kick i p) a:ℂ) • ((character (kick i p) : FieldFn N) * T a)

def planeVector (ℓ : ℝ) (p : Wave) (T : Axis N → FieldFn N) (a : Axis N) : FieldFn N :=
  ∑ i, ∑ c, ((component ℓ (kick i p) a:ℂ) * (component ℓ (kick i p) c:ℂ)) •
    ((character (kick i p) : FieldFn N) * T c)

theorem planeVector_bdd (ℓ : ℝ) (p : Wave) (ht : ∀ a, BoundedWave (T a)) (a : Axis N) :
    BoundedWave (planeVector ℓ p T a) :=
  BoundedWave.sum fun i _ ↦ BoundedWave.sum fun c _ ↦
    ((BoundedWave.phase (kick i p)).mul (ht c)).smul _

namespace WaveFrame

variable (A : WaveFrame ℓ f) (B : WaveFrame ℓ g)

theorem flux_sum {ι : Type*} {s : Finset ι} {F : ι → FieldFn N} (a : Axis N)
    (hf : ∀ i ∈ s, BoundedWave (F i)) :
    A.flux B a (∑ i ∈ s, F i) = ∑ i ∈ s, A.flux B a (F i) := by
  rw [flux,testPair_sum hf (B.first a).lp A.base.lp,testPair_sum hf B.base.lp (A.first a).lp,
    ← sum_add_distrib]
  rfl

theorem plane_first (hw : BoundedWave W) (hd : ∀ a, AxisJet ℓ a W (T a))
    (hr : ∀ x, conj (W x) = W x) (p : Wave) :
    A.currentChange B p (W*B.val) (W*A.val) = testPair (planeScalar ℓ p T) B.val A.val := by
  have ht (i : Fin N) (a : Axis N) (_ : a ∈ univ) :=
    ((BoundedWave.phase (kick i p)).mul (hd a).coeff).smul (component ℓ (kick i p) a:ℂ)
  rw [A.current_exp B (hw.lp B.base.lp) (hw.lp A.base.lp),planeScalar,testPair_smul,
    testPair_sum (fun i _ ↦ BoundedWave.sum (ht i)) B.base.lp A.base.lp,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [testPair_sum (ht i) B.base.lp A.base.lp,mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [A.potential_first B (AxisJet.phase _ _ _) (hd a) hr,testPair_smul]
  ring

theorem plane_second (hw : BoundedWave W) (hd : ∀ a, AxisJet ℓ a W (T a))
    (hr : ∀ x, conj (W x) = W x) (p : Wave) :
    A.stressChange B p (W*B.val) (W*A.val) = -∑ a, A.flux B a (planeVector ℓ p T a) := by
  have ht (a : Axis N) (i : Fin N) (c : Axis N) (_ : c ∈ univ) :=
    ((BoundedWave.phase (kick i p)).mul (hd c).coeff).smul
      ((component ℓ (kick i p) a:ℂ) * (component ℓ (kick i p) c:ℂ))
  rw [A.stress_exp B (hw.lp B.base.lp) (hw.lp A.base.lp)]
  have hexp (a : Axis N) : A.flux B a (planeVector ℓ p T a) =
      ∑ i, ∑ c, ((component ℓ (kick i p) a:ℂ)*(component ℓ (kick i p) c:ℂ)) *
        A.flux B a ((character (kick i p) : FieldFn N)*T c) := by
    unfold planeVector
    rw [A.flux_sum B a (fun i _ ↦ BoundedWave.sum (ht a i))]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [A.flux_sum B a (ht a i)]
    exact sum_congr rfl fun c _ ↦ A.flux_smul B a _ _
  simp_rw [hexp]
  conv_rhs => arg 1; rw [sum_comm]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold flux
  simp_rw [fun a c ↦ A.potential_second B (AxisJet.phase ℓ a (kick i p)) (AxisJet.phase ℓ c (kick i p))
    (hd a) (hd c) hr,mul_neg,mul_add,sum_neg_distrib,sum_add_distrib]
  congr 1
  conv_lhs => lhs; rw [sum_comm]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun c _ ↦ by rw [mul_comm (component _ _ _:ℂ)]

end WaveFrame

end CoulombBEC
