module

public import CoulombBEC.Axial

/-!
# Relative momentum along a density wave and its diagonal second derivatives
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {F Z : FieldFn N} {D Y : Axis N → FieldFn N} {ℓ : ℝ}

theorem block_relative (F Z : FieldFn N) (D Y : Axis N → FieldFn N)
    (ℓ : ℝ) (p : Wave) (j : Fin N) :
    relativeGrad F Z (blockDir ℓ p D j) (blockDir ℓ p Y j) =
      blockDir ℓ p (fun i ↦ relativeGrad F Z (D i) (Y i)) j := by
  funext X
  simp only [relativeGrad,blockDir,axial,sum_div,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun _ _ ↦ ?_
  ring

theorem same_label_square {A : Fin 3 → Fin 3 → FieldFn N}
    (h : ∀ a b, MemLp (A a b) 2 volume) (ℓ : ℝ) (p : Wave) :
    MemLp (axial ℓ p (fun a ↦ axial ℓ p (A a))) 2 volume ∧
    normSq (axial ℓ p (fun a ↦ axial ℓ p (A a))) ≤
      energy ℓ p ^ 2 * ∑ a, ∑ b, normSq (A a b) := by
  have hh a := axial_bound (h a) ℓ p
  have hk := axial_bound (fun a ↦ (hh a).1) ℓ p
  rw [sq,mul_assoc,mul_sum]
  exact ⟨hk.1,hk.2.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun a _ ↦ (hh a).2) (energy_nonneg ℓ p))⟩

variable {b : Box} {ψ z : Amp b.N} {A B : FieldFn b.N} {M R : Axis b.N → FieldFn b.N}

theorem Ground.parallel_relative (h : Ground b ψ) (hz : Domain b.side z)
    (ha : RealWave A ψ) (hb : RealWave B z)
    (hm : ∀ i, RealWave (M i) (momentum b.side i ψ))
    (hr : ∀ i, RealWave (R i) (momentum b.side i z)) (p : Wave) :
    let U := fun j ↦ relativeGrad A B (blockDir b.side p M j) (blockDir b.side p R j)
    (∀ j, MemLp (U j) 2 volume) ∧
      ∑ j, normSq (U j) ≤ energy b.side p * shiftForm b.side (form b.side ψ) z z := by
  obtain ⟨hl,hc⟩ := h.relative_l2 hz ha hb hm hr
  have ht := blockDir_bound hl b.side p
  simp only [block_relative]
  exact ⟨ht.1,ht.2.trans (mul_le_mul_of_nonneg_left hc (energy_nonneg _ _))⟩

theorem Ground.parallel_fourth (h : Ground b ψ) (ha : RealWave A ψ)
    (hm : ∀ i, RealWave (M i) (momentum b.side i ψ)) (p : Wave) :
    let U := blockDir b.side p M
    (∀ j, MemLp (fun X ↦ U j X / A X * U j X) 2 volume) ∧
      ∑ j, normSq (fun X ↦ U j X / A X * U j X) ≤
        energy b.side p ^ 2 * (2 * (hessianCost b ψ + fourthKinetic b ψ)) := by
  obtain ⟨hl,hc⟩ := h.log_fourth ha hm
  let T := fun j a c X ↦ M (j,c) X / A X * M (j,a) X
  have he (j) : (fun X ↦ blockDir b.side p M j X / A X * blockDir b.side p M j X) =
      axial b.side p (fun a ↦ axial b.side p (T j a)) := by
    funext X
    simp only [T,blockDir,axial,mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_div,sum_mul]
    refine sum_congr rfl fun c _ ↦ ?_
    ring
  have ht (j) := same_label_square (A := T j) (fun a c ↦ hl (j,a) (j,c)) b.side p
  simp only [he]
  rw [Fintype.sum_prod_type] at hc
  refine ⟨fun j ↦ (ht j).1, le_trans ?_ (mul_le_mul_of_nonneg_left hc (sq_nonneg _))⟩
  rw [mul_sum]
  exact sum_le_sum fun j _ ↦ (ht j).2

end CoulombBEC
