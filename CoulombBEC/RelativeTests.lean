module

public import CoulombBEC.PositionLaw
public import CoulombBEC.RelativeSite

/-!
# Uniform control of pair and triple statistics of a canonical minimizer
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {i j k : Fin b.N}

theorem Ground.pair_test (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hij : i ≠ j) {g : Site → ℝ}
    (hi : Integrable g volume) (hg : ∀ y, 0 ≤ g y) :
    Integrable (fun X ↦ g (relativeSite i j X)) (positionLaw F) ∧
    (∫ X, g (relativeSite i j X) ∂positionLaw F) ≤ marginalConstant 2 * ∫ y, g y := by
  have hc : DensityCap ψ {i,j} (marginalConstant (Finset.card {i,j})) := h.joint_marginal hl hd {i,j}
  rw [card_insert_of_notMem (by simpa using hij),card_singleton] at hc
  refine hc.test (marginalConstant_nn _) hF (relativeSite_preserving hij) ?_ hi hg
  intro m hm X z
  simp only [mem_insert,mem_singleton,not_or] at hm
  exact relativeSite_omit (Ne.symm hm.1) (Ne.symm hm.2) X z

theorem Ground.triple_test (h : Ground b ψ) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hF : RealWave F ψ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {g : Site × Site → ℝ}
    (hi : Integrable g (volume.prod volume)) (hg : ∀ y, 0 ≤ g y) :
    Integrable (fun X ↦ g (relativeSite i j X,relativeSite i k X)) (positionLaw F) ∧
    (∫ X, g (relativeSite i j X,relativeSite i k X) ∂positionLaw F) ≤
    marginalConstant 3 * ∫ y, g y ∂(volume.prod volume) := by
  have hc : DensityCap ψ {i,j,k} (marginalConstant (Finset.card {i,j,k})) := h.joint_marginal hl hd {i,j,k}
  rw [card_insert_of_notMem (by simp [hij,hik]),
    card_insert_of_notMem (by simpa using hjk),card_singleton] at hc
  refine hc.test (marginalConstant_nn _) hF (twoSites_preserving hij hik hjk) ?_ hi hg
  intro m hm X z
  simp only [mem_insert,mem_singleton,not_or] at hm
  exact Prod.ext (relativeSite_omit (Ne.symm hm.1) (Ne.symm hm.2.1) X z)
    (relativeSite_omit (Ne.symm hm.1) (Ne.symm hm.2.2) X z)

end CoulombBEC
