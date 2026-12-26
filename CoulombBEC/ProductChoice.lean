module

public import CoulombBEC.Mixture

/-!
# Tensorization of the probabilities for one and two labelled tests
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ι : Type} [Fintype ι] {p : Fin N → ι → ℝ}
    {a : Fin N → ι} {s : Finset (Fin N)} {k i j : Fin N}

open scoped Classical in
def mixedLaw (p : Fin N → ι → ℝ) (s : Finset (Fin N)) (a : Fin N → ι) (i : Fin N) (r : ι) :=
  if i ∈ s then p i r else if r = a i then (1 : ℝ) else 0

omit [Fintype ι] in
theorem mixedLaw_ne (h : i ≠ k) (r v : ι) :
    mixedLaw p s (Function.update a k r) i v = mixedLaw p (insert k s) a i v := by
  simp [mixedLaw,h]
  rw [Function.update_of_ne h]

theorem mixedLaw_single (hk : k ∉ s) (hp : ∑ r, p k r = 1) (v : ι) :
    ∑ r, mixedLaw p s (Function.update a k r) i v * p k r =
      mixedLaw p (insert k s) a i v := by
  classical
  by_cases hi : i = k
  · subst i
    simp [mixedLaw,hk,ite_mul]
  · simp only [mixedLaw_ne hi,← mul_sum,hp,mul_one]

theorem mixedLaw_pair (hk : k ∉ s) (hp : ∑ r, p k r = 1) (hij : i ≠ j) (v w : ι) :
    ∑ r, mixedLaw p s (Function.update a k r) i v *
      mixedLaw p s (Function.update a k r) j w * p k r =
      mixedLaw p (insert k s) a i v * mixedLaw p (insert k s) a j w := by
  by_cases hi : i = k
  · subst i
    simp only [mixedLaw_ne hij.symm,mul_right_comm _ (mixedLaw p (insert k s) a j w),
      ← sum_mul,mixedLaw_single hk hp]
  · simp only [mixedLaw_ne hi,mul_assoc,← mul_sum,mixedLaw_single hk hp]

def independentPayoff (u v : ι → ℝ) (g : ι → ι → ℝ) :=
  ∑ r, ∑ t, g r t * (u r * v t)

theorem mixedLaw_average (hk : k ∉ s) (hp : ∑ r, p k r = 1) (hij : i ≠ j)
    (g : ι → ι → ℝ) :
    ∑ r, independentPayoff (mixedLaw p s (Function.update a k r) i)
      (mixedLaw p s (Function.update a k r) j) g * p k r =
      independentPayoff (mixedLaw p (insert k s) a i)
        (mixedLaw p (insert k s) a j) g := by
  simp only [independentPayoff,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  simp only [mul_assoc (g v w),← mul_sum,mixedLaw_pair hk hp hij]

theorem mixedLaw_empty (g : ι → ι → ℝ) :
    independentPayoff (mixedLaw p ∅ a i) (mixedLaw p ∅ a j) g = g (a i) (a j) := by
  classical
  simp [independentPayoff,mixedLaw,mul_ite]

theorem mixedLaw_fee (hk : k ∉ s) (hp : ∑ r, p k r = 1) (g : ι → ℝ) :
    ∑ r, (∑ v, g v * mixedLaw p s (Function.update a k r) i v) * p k r =
      ∑ v, g v * mixedLaw p (insert k s) a i v := by
  simp only [sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,mixedLaw_single hk hp]

end CoulombBEC
