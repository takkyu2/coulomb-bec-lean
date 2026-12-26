module

public import CoulombBEC.CellCount
public import CoulombBEC.Damping

/-!
# Derivative estimate for arbitrary moments of the local count
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} (s : Finset Wave) (c : Wave → ℝ)

def countJet (ℓ : ℝ) (a : Axis N) (X : Torus N) :=
  ∑ i, (-conj (packetJet ℓ s (kick i) c a X) * trigSum s (kick i) c X + conj (trigSum s (kick i) c X) * packetJet ℓ s (kick i) c a X)

theorem count_observable (ℓ : ℝ) :
    Observable ℓ (fun X : Torus N ↦ (softCount s c X:ℂ)) (countJet s c ℓ) := by
  apply (Observable.sum univ fun i ↦ fun _ ↦
    (trig_observable ℓ s (kick i) c).conjugate.mul (trig_observable ℓ s (kick i) c)).congr
  · intro X
    simp only [softCount,Complex.ofReal_sum,Complex.ofReal_pow,Complex.conj_mul']
  · exact fun _ _ ↦ rfl

theorem countJet_bound
    (hv : ∀ (i : Fin N) X, ‖trigSum s (kick i) c X‖ ≤ 1)
    (hg : ∀ (i : Fin N) X, jetEnergy (packetJet ℓ s (kick i) c) X ≤
      cellSlope * ‖trigSum s (kick i) c X‖^2) (X : Torus N) :
    jetEnergy (countJet s c ℓ) X ≤ 4 * cellSlope * softCount s c X := by
  have he (i : Fin N) (a : Axis N) : ‖-conj (packetJet ℓ s (kick i) c a X) * trigSum s (kick i) c X +
      conj (trigSum s (kick i) c X) * packetJet ℓ s (kick i) c a X‖^2 ≤ 4 * ‖packetJet ℓ s (kick i) c a X‖^2 := by
    rw [show 4 * ‖packetJet ℓ s (kick i) c a X‖^2 = (2 * ‖packetJet ℓ s (kick i) c a X‖)^2 by ring]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,norm_neg,Complex.norm_conj]
    nlinarith [norm_nonneg (packetJet ℓ s (kick i) c a X),hv i X]
  have hz (i : Fin N) (a : Axis N) (ha : a.1 ≠ i) : packetJet ℓ s (kick i) c a X = 0 := by
    simp [packetJet,trigSum,component,ha]
  have hu (a : Axis N) : ‖countJet s c ℓ a X‖^2 ≤ ∑ i, 4 * ‖packetJet ℓ s (kick i) c a X‖^2 := by
    unfold countJet
    rw [sum_eq_single_of_mem a.1 (mem_univ a.1)]
    · exact (he _ _).trans (single_le_sum (f := fun i ↦ 4 * ‖packetJet ℓ s (kick i) c a X‖^2)
        (fun i _ ↦ by positivity) (mem_univ a.1))
    · intro i _ hi
      simp [hz i a (Ne.symm hi)]
  refine (sum_le_sum (s := univ) fun a _ ↦ hu a).trans ?_
  rw [sum_comm]
  unfold softCount
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg i X) (by norm_num)

def powerJet (ℓ : ℝ) (n : ℕ) (a : Axis N) (X : Torus N) :=
  (n:ℂ) * (softCount s c X:ℂ) ^ (n-1) * countJet s c ℓ a X

theorem power_test (ℓ : ℝ) (n : ℕ) : Observable ℓ
    (fun X : Torus N ↦ (softCount s c X:ℂ) ^ n) (powerJet s c ℓ n) :=
  (count_observable s c ℓ).pow n

theorem count_power_cost
    (hv : ∀ (i : Fin N) X, ‖trigSum s (kick i) c X‖ ≤ 1)
    (hg : ∀ (i : Fin N) X, jetEnergy (packetJet ℓ s (kick i) c) X ≤
      cellSlope * ‖trigSum s (kick i) c X‖^2) (X : Torus N) (n : ℕ) :
    jetEnergy (powerJet s c ℓ (n+1)) X ≤
      ((n:ℝ)+1)^2 * (4 * cellSlope) * softCount s c X ^ (2*n+1) := by
  simp only [jetEnergy,powerJet,norm_mul,norm_pow,mul_pow,
    Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (count_nn _ _ _),
    Nat.add_sub_cancel,← mul_sum]
  simp only [Nat.cast_add,Nat.cast_one]
  have he := countJet_bound s c hv hg X
  refine (mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ ((n:ℝ)+1)^2 * (softCount s c X ^ n)^2 by positivity)).trans_eq ?_
  ring

end CoulombBEC
