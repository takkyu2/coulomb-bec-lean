module

public import CoulombBEC.Contact

/-!
# Contracting the momentum double commutator over all particle coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

theorem component_add (ℓ : ℝ) (x v : Config N) (a : Axis N) :
    component ℓ (x + v) a = component ℓ x a + component ℓ v a := by
  simp [component,add_mul]

theorem component_cross (ℓ : ℝ) (x v : Config N) :
    2 * ∑ a, component ℓ x a * component ℓ (x+v) a =
      free ℓ x + free ℓ (x+v) - free ℓ v := by
  simp only [free_components, component_add,← sum_add_distrib,← sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem corr_momentum (hf : Regular ℓ f) (v : Config N) :
    2 * ∑ a, corr (momentum ℓ a f) (momentum ℓ a f) v =
      corr (lap ℓ f) f v + corr f (lap ℓ f) v - free ℓ v * corr f f v := by
  have hh (a : Axis N) (_ : a ∈ univ) := (hf.momentum a).corr_sum (hf.momentum a) v
  have ha := hf.lap.corr_sum hf.domain.square v
  have hb := hf.domain.square.corr_sum hf.lap v
  have hc := (hf.domain.corr_sum hf.domain v).mul_left (free ℓ v)
  unfold corr
  rw [← Summable.tsum_finsetSum hh,← tsum_mul_left,← tsum_mul_left,
    ← ha.tsum_add hb,← (ha.add hb).tsum_sub hc]
  refine tsum_congr fun x ↦ ?_
  have he (a : Axis N) : momentum ℓ a f x * momentum ℓ a f (x + v) =
      component ℓ x a * component ℓ (x + v) a * (f x * f (x+v)) := by unfold momentum; ring
  simp only [he, ← sum_mul]
  rw [← mul_assoc,component_cross,lap,lap]
  ring

theorem pairs_momentum (hf : Regular ℓ f) (p : Wave) :
    2 * ∑ a, pairs (momentum ℓ a f) (momentum ℓ a f) p =
      2 * pairs f (lap ℓ f) p - 2 * energy ℓ p * pairs f f p := by
  rw [show 2 * pairs f (lap ℓ f) p = pairs (lap ℓ f) f p + pairs f (lap ℓ f) p by
      rw [pairs_swap, two_mul]]
  unfold pairs
  rw [sum_comm (f := fun a i ↦ ∑ j : Fin N, if i = j then 0 else
    corr (momentum ℓ a f) (momentum ℓ a f) (transfer i j p))]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · simp [hij]
  simp only [ite_eq_right hij,← mul_sum,corr_momentum hf,transfer_cost ℓ hij]

theorem grad_momentum (hf : Regular ℓ f) :
    ∑ a, grad ℓ (momentum ℓ a f) (momentum ℓ a f) = grad ℓ f (lap ℓ f) := by
  have hh (a : Axis N) (_ : a ∈ univ) := (hf.momentum a).grad_sum (hf.momentum a)
  unfold grad
  rw [← Summable.tsum_finsetSum hh]
  refine tsum_congr fun x ↦ ?_
  simp only [momentum, ← mul_sum, ← sq, mul_pow, ← sum_mul,← free_components,lap]
  ring

theorem mass_momentum (hf : Regular ℓ f) :
    ∑ a, mass (momentum ℓ a f) = kinetic ℓ f := by
  unfold mass kinetic
  rw [← Summable.tsum_finsetSum (fun a (_ : a ∈ univ) ↦ (hf.momentum a).1)]
  exact tsum_congr fun x ↦ by simp only [momentum,mul_pow,← sum_mul,← free_components]

end CoulombBEC
