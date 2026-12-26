module

public import CoulombBEC.CosineDrift

/-!
# The characteristic function of the kinetic occupation measure
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

def waveCos (r : Site) (p : Wave) := (waveFn (-p) r).re

theorem waveCos_eq (r : Site) (p : Wave) : waveCos r p = (waveFn p r).re := by
  rw [waveCos,wave_neg,Complex.conj_re]

theorem waveCos_le (r : Site) (p : Wave) : |waveCos r p| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (wave_norm _ _)

def kineticCos (ℓ : ℝ) (f : Amp N) (r : Site) :=
  ∑ a, ∑ i, dot (CoulombBEC.momentum ℓ (i,a) f) (cosineShift r i (CoulombBEC.momentum ℓ (i,a) f))

theorem Regular.kinetic_character (hf : Regular ℓ f) (r : Site) :
    HasSum (fun x ↦ (∑ i, waveCos r (x i) * energy ℓ (x i)) * f x^2)
      (kineticCos ℓ f r) := by
  have hh (a : Fin 3) (_ : a ∈ univ) (i : Fin N) (_ : i ∈ univ) :
      HasSum (fun x ↦ CoulombBEC.momentum ℓ (i,a) f x * cosineShift r i (CoulombBEC.momentum ℓ (i,a) f) x)
        (dot (CoulombBEC.momentum ℓ (i,a) f) (cosineShift r i (CoulombBEC.momentum ℓ (i,a) f))) := by
    rw [dot_eq]
    exact (product_summable (hf.momentum (i,a)).1
      ((hf.momentum (i,a)).cosine r i).1).hasSum
  refine (hasSum_sum fun a ha ↦ hasSum_sum (hh a ha)).congr_fun fun x ↦ ?_
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [energy_components,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [waveCos_eq]
  unfold cosineShift CoulombBEC.momentum component
  ring

theorem Regular.kinetic_cos_sum (hf : Regular ℓ f) (r : Site) :
    HasSum (fun p ↦ waveCos r p * (energy ℓ p * occupation f p)) (kineticCos ℓ f r) := by
  have ha : HasSum (fun x ↦ (∑ i, (waveCos r (x i) + 1) * energy ℓ (x i)) * f x^2)
      (kineticCos ℓ f r + kinetic ℓ f) := by
    refine ((hf.kinetic_character r).add hf.domain.2.hasSum).congr_fun fun x ↦ ?_
    simp only [free,add_mul,one_mul,sum_add_distrib]
  have hh := weighted_occupation (f := fun p ↦ (waveCos r p + 1) * energy ℓ p)
    (fun p ↦ mul_nonneg (by linarith only [(abs_le.mp (waveCos_le r p)).1])
      (energy_nonneg _ _)) ha.summable
  rw [ha.tsum_eq] at hh
  have hu := hh.sub hf.domain.occupation_kinetic
  rw [add_sub_cancel_right] at hu
  refine hu.congr_fun fun p ↦ ?_
  ring

end CoulombBEC
