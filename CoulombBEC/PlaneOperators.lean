module

public import CoulombBEC.StressOperator

/-!
# Decomposing the physical current and stress into coordinate operators
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

def jetPart (ℓ : ℝ) (k : Config N) (a : Axis N) (f : Amp N) : Amp N :=
  move (-k) ((2:ℝ) • momentum ℓ a f + component ℓ k a • f)

def stressPart (ℓ : ℝ) (k : Config N) (a c : Axis N) (f : Amp N) : Amp N :=
  move (-k) (momentum ℓ a (momentum ℓ c f) + component ℓ k a • momentum ℓ c f)

theorem kick_contract (ℓ : ℝ) (i : Fin N) (p : Wave) (x : Config N) :
    ∑ a, component ℓ (kick i p) a * component ℓ x a = twiceDot ℓ p (x i) / 2 := by
  have he (j : Fin N) (a : Fin 3) :
      component ℓ (kick i p) (j,a) = if j = i then p a * mesh ℓ else 0 := by
    by_cases h : j = i
    · simp [h,component]
    · simp [component,h]
  rw [Fintype.sum_prod_type]
  simp only [he,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true]
  simp only [twiceDot,component]
  ring

theorem component_opp (ℓ : ℝ) (k : Config N) (a : Axis N) :
    component ℓ (-k) a = -component ℓ k a := by simp [component]

theorem jet_parts (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) :
    jet ℓ i p f = ∑ a, component ℓ (kick i p) a • jetPart ℓ (kick i p) a f := by
  funext x
  simp only [jet,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jetPart,move,Pi.add_apply,
    ← sub_eq_add_neg,momentum]
  let y := x - kick i p
  let k := kick i p
  have he (a : Axis N) : component ℓ k a *
      (2*(component ℓ y a*f y) + component ℓ k a*f y) =
      (2 * (component ℓ k a*component ℓ y a) + component ℓ k a * component ℓ k a)*f y := by ring
  simp only [← show k = kick i p from rfl,← show y = x - k from rfl,he,← sum_mul,
    sum_add_distrib,← mul_sum]
  unfold k
  rw [kick_contract,kick_contract,kick_same,twiceDot_self,velocity]
  ring

theorem stress_parts (ℓ : ℝ) (i : Fin N) (p : Wave) (f : Amp N) :
    stressBlock ℓ i p f = ∑ a, ∑ c, (component ℓ (kick i p) a * component ℓ (kick i p) c) •
      stressPart ℓ (kick i p) a c f := by
  funext x
  let k := kick i p
  let y := x + -k
  have he (a c : Axis N) : component ℓ k a * component ℓ k c *
      (component ℓ y a*(component ℓ y c*f y) + component ℓ k a*(component ℓ y c*f y)) =
      component ℓ k a * component ℓ x a * (component ℓ k c * component ℓ y c * f y) := by
    unfold y
    rw [component_add,component_opp]
    ring
  dsimp only [y,k] at he
  simp only [stressBlock,longitudinal_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    stressPart,move,Pi.add_apply,momentum,he,← mul_sum,← sum_mul]
  rw [kick_contract,kick_contract]
  rfl

end CoulombBEC
