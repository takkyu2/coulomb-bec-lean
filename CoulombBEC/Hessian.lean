module

public import CoulombBEC.MomentumSum
public import CoulombBEC.PotentialMoment
public import CoulombBEC.Bootstrap

/-!
# Exact contact sum rule and a volume-independent second derivative bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

variable {b : Box} {ψ : Amp b.N}

theorem interaction_momentum (hf : Regular b.side ψ) :
    (∑ a, interaction (green b.side) (momentum b.side a ψ) (momentum b.side a ψ)) =
      interaction (green b.side) ψ (lap b.side ψ) +
      (pairs ψ ψ 0 - contact ψ) / (4 * b.N : ℝ) := by
  have hh (a : Axis b.N) (_ : a ∈ univ) :=
    interaction_summable b.side_pos (hf.momentum a) (hf.momentum a) (abs_green_le _)
  have hx := Summable.of_abs (regular_summable hf hf.lap)
  have hy := hf.pairs_sum hf b.side_pos
  have hz := hasSum_ite_eq (0 : Wave) (pairs ψ ψ 0)
  unfold interaction contact
  rw [← sum_div, ← Summable.tsum_finsetSum hh,← add_div,← hz.tsum_eq,
    ← hz.summable.tsum_sub hy,← hx.tsum_add (hz.summable.sub hy)]
  congr 1
  refine tsum_congr fun p ↦ ?_
  rw [← mul_sum]
  have he := congrArg (fun r ↦ green b.side p * r) (pairs_momentum hf p)
  have hg := green_poisson b.side_pos p
  by_cases hp : p = 0
  · simp [hp]
  simp only [ite_eq_right hp] at hg ⊢
  linear_combination he / 2 - pairs ψ ψ p * hg

theorem hessian_formula (h : Ground b ψ) :
    hessianCost b ψ = ((b.N : ℝ) * (b.N - 1) - contact ψ) / (4 * b.N) := by
  have hf := h.eigen.regular
  have hl : Boson (lap b.side ψ) := by
    intro σ x
    rw [lap,lap,free_perm,h.2.1 σ]
  have he := h.eigen.strong hf.lap hl
  have ht : dot ψ (lap b.side ψ) = kinetic b.side ψ := by
    simp only [dot_eq,lap,kinetic,sq]
    exact tsum_congr fun x ↦ by ring
  rw [shiftForm,ht] at he
  unfold hessianCost shiftForm
  simp only [sum_sub_distrib, sum_add_distrib, dot_self, ← mul_sum,grad_momentum hf,
    interaction_momentum hf, mass_momentum hf,pairs_zero h]
  linarith

theorem hessian_bounds (h : Ground b ψ) :
    0 ≤ hessianCost b ψ ∧ hessianCost b ψ ≤ ((b.N : ℝ) - 1) / 4 := by
  refine ⟨sum_nonneg fun a _ ↦ h.bottom.nonneg (h.eigen.regular.momentum a),?_⟩
  have hn := b.num_pos
  rw [hessian_formula h]
  refine (div_le_div_of_nonneg_right
    (sub_le_self _ (h.eigen.regular.contact_nonneg b.side_pos)) (by positivity : 0 ≤ 4 * (b.N:ℝ))).trans ?_
  exact le_of_eq (by field_simp)

theorem regular_fourth (hf : Regular b.side ψ) :
    HasSum (fun x ↦ (∑ i, energy b.side (x i) ^ 2) * ψ x ^ 2) (fourthKinetic b ψ) ∧
    fourthKinetic b ψ = ∑ a : Axis b.N,
      labelKinetic b.side a.1 (momentum b.side a ψ) := by
  have hh := hasSum_sum (s := univ) (fun a (_ : a ∈ univ) ↦
    (hf.momentum a).label_kinetic a.1)
  have he (x : Config b.N) : (∑ a : Axis b.N, energy b.side (x a.1) *
      (momentum b.side a ψ x)^2) = (∑ i, energy b.side (x i)^2) * ψ x ^ 2 := by
    rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [momentum,mul_pow,← mul_sum,← sum_mul]
    rw [show ∑ a : Fin 3, component b.side x (i,a) ^ 2 = energy b.side (x i) from
      (energy_components b.side (x i)).symm,sq (energy _ _),mul_assoc]
  simp only [he] at hh
  exact ⟨hh.summable.hasSum,hh.tsum_eq⟩

theorem fourth_bound (h : Ground b ψ) (hl : 1 ≤ b.side) :
    fourthKinetic b ψ ≤ hessianCost b ψ + (packetCost + 1/2) * kinetic b.side ψ := by
  have hf := h.eigen.regular
  rw [(regular_fourth hf).2, hessianCost, ← mass_momentum hf, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun a _ ↦ h.label_bound hl (hf.momentum a) a.1

end CoulombBEC
