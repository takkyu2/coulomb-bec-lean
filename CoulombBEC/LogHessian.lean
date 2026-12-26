module

public import CoulombBEC.Relative
public import CoulombBEC.Hessian

/-!
# Second derivatives of the logarithm tested on the ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

variable {N : ℕ} {ℓ : ℝ} {f : Amp N}

theorem Domain.partial_mass (hf : Domain ℓ f) (k : Fin N) :
    ∑ a : Fin 3, mass (momentum ℓ (k,a) f) = labelKinetic ℓ k f := by
  unfold mass labelKinetic
  rw [← Summable.tsum_finsetSum (fun a (_ : a ∈ univ) ↦ hf.momentum_sq (k,a))]
  exact tsum_congr fun x ↦ by simp only [momentum,mul_pow,← sum_mul,energy_components,component]

theorem normSq_diff {F G : FieldFn N} (hf : MemLp F 2 volume) (hg : MemLp G 2 volume) :
    normSq (fun X ↦ F X - G X) ≤ 2 * (normSq F + normSq G) := by
  unfold normSq
  rw [← integral_add (normSq_int hf) (normSq_int hg),← integral_const_mul]
  refine integral_mono (normSq_int (hf.sub hg)) (((normSq_int hf).add (normSq_int hg)).const_mul 2)
    (fun X ↦ ?_)
  change ‖F X - G X‖^2 ≤ 2 * (‖F X‖^2 + ‖G X‖^2)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖F X‖-‖G X‖)])

variable {b : Box} {ψ : Amp b.N} {A : FieldFn b.N} {D : Axis b.N → FieldFn b.N}
    {J : Axis b.N → Axis b.N → FieldFn b.N}

theorem Ground.log_hessian (h : Ground b ψ) (ha : RealWave A ψ)
    (hd : ∀ i, RealWave (D i) (momentum b.side i ψ))
    (hj : ∀ j i, RealWave (J j i) (momentum b.side i (momentum b.side j ψ))) :
    (∀ j i, MemLp (relativeGrad A (D j) (D i) (J j i)) 2 volume) ∧
      ∑ j, ∑ i, normSq (relativeGrad A (D j) (D i) (J j i)) ≤ hessianCost b ψ := by
  have hh j := h.relative_l2 (h.eigen.regular.momentum j) ha (hd j) hd (hj j)
  exact ⟨fun j ↦ (hh j).1,sum_le_sum fun j _ ↦ (hh j).2⟩

theorem Regular.second_fields (hf : Regular ℓ f) :
    ∃ Q : Axis N → Axis N → FieldFn N,
      ∀ j i, RealWave (Q j i) (CoulombBEC.momentum ℓ i (CoulombBEC.momentum ℓ j f)) := by
  choose Q hq using fun j ↦ (hf.momentum j).momentum_fields
  exact ⟨Q,hq⟩

theorem log_product_lp {F G D J : FieldFn N} (hj : MemLp J 2 volume)
    (hr : MemLp (relativeGrad F G D J) 2 volume) :
    MemLp (fun X ↦ D X / F X * G X) 2 volume ∧
      normSq (fun X ↦ D X / F X * G X) ≤ 2*(normSq J + normSq (relativeGrad F G D J)) := by
  have he : (fun X ↦ D X / F X * G X) = fun X ↦ J X - relativeGrad F G D J X := by
    funext X
    simp [relativeGrad]
  rw [he]
  exact ⟨hj.sub hr,normSq_diff hj hr⟩

theorem Ground.log_fourth (h : Ground b ψ) (ha : RealWave A ψ)
    (hd : ∀ i, RealWave (D i) (momentum b.side i ψ)) :
    (∀ j i, MemLp (fun X ↦ D i X / A X * D j X) 2 volume) ∧
      ∑ j : Axis b.N, ∑ a : Fin 3, normSq (fun X ↦ D (j.1,a) X / A X * D j X) ≤
        2 * (hessianCost b ψ + fourthKinetic b ψ) := by
  obtain ⟨J,hj⟩ := h.eigen.regular.second_fields
  obtain ⟨hr,hc⟩ := h.log_hessian ha hd hj
  have hdj (j i) := log_product_lp (hj j i).lp (hr j i)
  refine ⟨fun j i ↦ (hdj j i).1,?_⟩
  rw [add_comm,(regular_fourth h.eigen.regular).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) (by norm_num : (0:ℝ) ≤ 2))
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  refine le_trans (sum_le_sum fun a _ ↦ (hdj j (j.1,a)).2) ?_
  rw [← mul_sum,sum_add_distrib]
  simp only [(hj _ _).mass_eq, (h.eigen.regular.momentum j).partial_mass]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num)
  rw [Fintype.sum_prod_type]
  refine single_le_sum (f := fun k ↦ ∑ a : Fin 3, normSq
    (relativeGrad A (D j) (D (k,a)) (J j (k,a)))) ?_ (mem_univ j.1)
  exact fun _ _ ↦ sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

end CoulombBEC
