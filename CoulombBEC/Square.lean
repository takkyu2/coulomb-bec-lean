module

public import CoulombBEC.Bilinear

/-!
# Square-summable vectors for the operator-domain eigen-equation
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f g h : Amp N}

def Square (f : Amp N) := Summable fun x ↦ f x ^ 2

theorem Domain.square (hf : Domain ℓ f) : Square f := hf.1

theorem Square.zero (N : ℕ) : Square (0 : Amp N) := by simp [Square]

theorem Square.add (hf : Square f) (hg : Square g) : Square (f + g) :=
  ((Summable.add hf hg).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_sum_bound _ _)

theorem Square.sub (hf : Square f) (hg : Square g) : Square (f - g) :=
  ((Summable.add hf hg).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun _ ↦ sq_sub_bound _ _)

theorem Square.scalar (hf : Square f) (t : ℝ) : Square (t • f) := by
  simpa only [Square, Pi.smul_apply, smul_eq_mul, mul_pow] using Summable.mul_left (t ^ 2) hf

theorem Square.sum {ι : Type*} (s : Finset ι) {v : ι → Amp N}
    (hv : ∀ i ∈ s, Square (v i)) : Square (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Square.zero]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hv i (mem_insert_self _ _)).add (ih fun j hj ↦ hv j (mem_insert_of_mem hj))

theorem Square.move (hf : Square f) (u : Config N) : Square (fun x ↦ f (x + u)) :=
  shift_series hf _

theorem Square.corr_sum (hf : Square f) (hg : Square g) (u : Config N) :
    Summable fun x ↦ f x * g (x + u) := product_summable hf (hg.move u)

theorem Square.dot_add (hf : Square f) (hg : Square g) (hh : Square h) :
    dot f (g + h) = dot f g + dot f h := by
  simp only [dot_eq, Pi.add_apply, mul_add, (product_summable hf hg).tsum_add
    (product_summable hf hh)]

theorem Square.dot_sub (hf : Square f) (hg : Square g) (hh : Square h) :
    dot f (g - h) = dot f g - dot f h := by
  simp only [dot_eq, Pi.sub_apply, mul_sub, (product_summable hf hg).tsum_sub
    (product_summable hf hh)]

theorem Square.dot_sum {ι : Type*} (s : Finset ι) (hf : Square f)
    {v : ι → Amp N} (hv : ∀ i ∈ s, Square (v i)) :
    dot f (∑ i ∈ s, v i) = ∑ i ∈ s, dot f (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_eq]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Square (v j) := fun j hj ↦ hv j (mem_insert_of_mem hj)
    rw [sum_insert hi, sum_insert hi, hf.dot_add (hv i (mem_insert_self i s)) (Square.sum s hs), ih hs]

end CoulombBEC
