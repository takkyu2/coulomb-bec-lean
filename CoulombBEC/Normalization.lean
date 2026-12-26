module

public import CoulombBEC.DoubleInsertion

/-!
# Cancellation of both retained partition functions, including zero denominators
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

def fullLoss (r s r' s' v w l : ℝ) := (r+s)+(r'+s')+v+l+w

theorem normalise_four {D F F' d d' d₀ a a' b G Z r s r' s' v w l : ℝ}
    (hf : 0 ≤ F) (hf' : 0 ≤ F') (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hg : 0 ≤ G)
    (ho : RatioBand D (F * F' * d₀) v)
    (hz : RatioBand Z (G*b) w)
    (hl : d₀ * a * a' ≤ exp l * (d * d' * b)) :
    D * (exp (r+s) * a / (F*d) * (exp (r'+s') * a' / (F'*d')) * G) ≤
      exp (fullLoss r s r' s' v w l) * Z := by
  let t := (r+s)+(r'+s')+v
  let c := F * F' * d * d'
  calc
    _ ≤ exp v * (F * F' * d₀) *
        (exp (r+s) * a / (F*d) * (exp (r'+s') * a' / (F'*d')) * G) :=
      mul_le_mul_of_nonneg_right ho.upper (by positivity)
    _ = exp t * (F * F' * G) * (d₀ * a * a') / c := by
      simp only [t,exp_add,c,div_eq_mul_inv,mul_inv]
      ring
    _ ≤ exp t * (F * F' * G) * (exp l * (d * d' * b)) / c :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
        (by unfold c; positivity)
    _ = exp (t+l) * (c * (G*b) / (c*1)) := by
      rw [exp_add t l,mul_one]
      unfold c
      ring
    _ ≤ exp (t+l) * (G*b) := by
      have hh := div_shared (c:=c) (mul_nonneg hg hb) zero_le_one
      rw [div_one] at hh
      exact mul_le_mul_of_nonneg_left hh (exp_pos _).le
    _ ≤ exp (fullLoss r s r' s' v w l) * Z := by
      refine (mul_le_mul_of_nonneg_left hz.symm.upper (exp_pos _).le).trans_eq ?_
      rw [← mul_assoc,← exp_add]
      rfl

end CoulombBEC
