module

public import CoulombBEC.Diagonal
public import CoulombBEC.Hessian
public import CoulombBEC.Scale

/-!
# The diagonal estimate after removal of the momentum cutoff
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ε R : ℝ} {s : Finset (Config b.N)} {f : Amp b.N}

theorem OnCore.scaled_diagonal (hf : OnCore s f) (hr : 0 < R) (he : 0 < ε) :
    ((1-2*ε) * (b.N:ℝ)^2 - b.N * sampler (R*b.side) 0) * mass f ≤
    contact f + (b.N:ℝ)/ε * (32/R^2 * kinetic b.side f + 8/R^4 * fourthKinetic b f) := by
  refine (hf.diagonal (mul_pos hr b.side_pos) b.num_pos he).trans_eq ?_
  have h4 : fourthKinetic b f = ∑ x ∈ s, (∑ i, energy b.side (x i)^2) * f x^2 :=
    tsum_eq_sum fun x hx ↦ by simp [hf x hx]
  congr 2
  rw [sum_comm,h4,hf.kinetic_eq,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [free,sum_mul,sum_mul,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [energy_rescale b.side hr]
  ring

theorem contact_lower (hf : Regular b.side f) (hr : 0 < R) (he : 0 < ε) :
    ((1-2*ε) * (b.N:ℝ)^2 - b.N * sampler (R*b.side) 0) * mass f ≤
    contact f + (b.N:ℝ)/ε * (32/R^2 * kinetic b.side f + 8/R^4 * fourthKinetic b f) := by
  have ht : Tendsto (fun n ↦ kinetic b.side (testCut b.side n f))
      atTop (𝓝 (kinetic b.side f)) := core_squares _ _ hf.domain.2
  have hu : Tendsto (fun n ↦ fourthKinetic b (testCut b.side n f))
      atTop (𝓝 (fourthKinetic b f)) := core_squares _ _ (regular_fourth hf).1.summable
  exact le_of_tendsto_of_tendsto' ((core_mass hf.domain).const_mul _)
    ((hf.contact_limit b.side_pos).add (((ht.const_mul _).add (hu.const_mul _)).const_mul _))
    fun n ↦ (testCut_core b.side_pos f n).scaled_diagonal hr he

theorem hessian_absorb (h : Ground b f) (hl : 1 ≤ b.side) (hr : 0 < R) :
    2 * hessianCost b f ≤ (8/R^4) * b.N + sampler (R*b.side) 0 +
    (8*R^2 + 2 * (packetCost+1/2)) * kinetic b.side f := by
  have hn := b.num_pos
  have hd := contact_lower h.eigen.regular hr (by positivity : 0 < 4/R^4)
  rw [h.2.2.1,mul_one,show (b.N:ℝ)/(4/R^4) * (32/R^2 * kinetic b.side f +
      8/R^4 * fourthKinetic b f) = (b.N:ℝ)*(8*R^2 * kinetic b.side f + 2*fourthKinetic b f)
        by field_simp; ring] at hd
  have hh := (eq_div_iff (by positivity : 4*(b.N:ℝ) ≠ 0)).mp (hessian_formula h)
  apply (mul_le_mul_iff_right₀ hn).mp
  linear_combination hd + hh + 2*(b.N:ℝ) * fourth_bound h hl + hn.le

end CoulombBEC
