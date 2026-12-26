module

public import CoulombBEC.JetPartition

/-!
# An exact polynomial selection with derivative cost concentrated on the packet
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {ι : Type} {s : Finset ι} {c m : ι → ℝ} {v : ι → ℂ} {z d : ℂ}

def miss (z v : ℂ) := 1 - conj z * v
def missD (z d v : ℂ) (m : ℝ) := (conj d - conj z * m) * v

theorem selector_mass (hc : ∑ i ∈ s, c i = 1) (hv : ∀ i ∈ s, ‖v i‖ = 1)
    (hz : ∑ i ∈ s, (c i:ℂ) * v i = z) :
    ‖z‖^2 + ∑ i ∈ s, c i * ‖miss z (v i)‖^2 = 1 := by
  have he (i) (hi : i ∈ s) :
      c i * ‖miss z (v i)‖^2 =
        c i * (1 + ‖z‖^2) - (conj z * ((c i:ℂ) * v i)).re * 2 := by
    rw [miss,sub_eq_add_neg,show (1:ℂ) + -(conj z * v i) =
        1*1+(-conj z)*(v i) by ring,sq_cross_term]
    simp only [norm_one,norm_neg,Complex.norm_conj,hv i hi,map_one,one_mul,
      neg_mul,Complex.neg_re,mul_left_comm (conj z) (c i:ℂ),Complex.re_ofReal_mul]
    ring
  rw [sum_congr rfl he,sum_sub_distrib,← sum_mul,hc,← sum_mul,
    ← Complex.re_sum,← mul_sum,hz,Complex.conj_mul']
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

theorem selector_cross (hv : ∀ i ∈ s, ‖v i‖ = 1) (hz : ∑ i ∈ s, (c i:ℂ) * v i = z)
    (hd : ∑ i ∈ s, (c i:ℂ) * ((m i:ℂ) * v i) = d)
    (hc : ∑ i ∈ s, c i = 1) (hm : ∑ i ∈ s, c i * m i = 0) :
    conj z * d + ∑ i ∈ s, (c i:ℂ) * (conj (miss z (v i)) * missD z d (v i) (m i)) = 0 := by
  have he (i) (hi : i ∈ s) :
      (c i:ℂ) * (conj (miss z (v i)) * missD z d (v i) (m i)) =
        conj d * ((c i:ℂ)*v i) - conj z * ((c i:ℂ)*((m i:ℂ)*v i)) -
        z * conj d * c i + z * conj z * ((c i:ℂ) * m i) := by
    have hu : conj (v i) * v i = 1 := by rw [Complex.conj_mul',hv i hi]; norm_num
    simp only [miss,missD,map_sub,map_one,map_mul,Complex.conj_conj]
    linear_combination (-(c i:ℂ)*z*(conj d-conj z*m i)) * hu
  rw [sum_congr rfl he,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum,hz,hd,← Complex.ofReal_sum,hc]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,hm,Complex.ofReal_zero,Complex.ofReal_one]
  ring

theorem selector_deriv (hv : ∀ i ∈ s, ‖v i‖ = 1)
    (hc : ∑ i ∈ s, c i = 1) (hm : ∑ i ∈ s, c i * m i = 0) (z d : ℂ) :
    ‖d‖^2 + ∑ i ∈ s, c i * ‖missD z d (v i) (m i)‖^2 =
      2*‖d‖^2 + ‖z‖^2 * ∑ i ∈ s, c i * m i^2 := by
  have he (i) (hi : i ∈ s) :
      c i * ‖missD z d (v i) (m i)‖^2 = c i * ‖d‖^2 +
        ‖z‖^2 * (c i * m i^2) - 2 * (d * conj z).re * (c i * m i) := by
    rw [missD,norm_mul,hv i hi,mul_one,
      show conj d - conj z * (m i:ℂ) = conj d * 1 + (-conj z) * m i by ring,sq_cross_term]
    simp only [norm_one,norm_neg,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      map_one,Complex.conj_conj,one_mul,mul_neg,neg_mul,Complex.neg_re,Complex.re_mul_ofReal]
    ring
  rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib,← sum_mul,hc,← mul_sum,← mul_sum,hm]
  ring

end CoulombBEC
