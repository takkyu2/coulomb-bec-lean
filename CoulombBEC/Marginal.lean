module

public import CoulombBEC.TaggedKinetic
public import CoulombBEC.ProbeDerivative

/-!
# Fourier subsolution inequality for the joint position density of labelled particles
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {N : ℕ} {ι : Type*} {b : Box} {ψ : Amp b.N}

def taggedAxes (I : Finset (Fin N)) : Finset (Axis N) := I ×ˢ univ

def carried (I : Finset (Fin N)) (x : Config N) := ∀ i ∉ I, x i = 0

theorem carried.sub {I : Finset (Fin N)} {x y : Config N}
    (hx : carried I x) (hy : carried I y) : carried I (x-y) := by
  intro i hi
  simp only [Pi.sub_apply,hx i hi,hy i hi,sub_self]

theorem carried.zero {I : Finset (Fin N)} {x : Config N} (hx : carried I x)
    {a : Axis N} (ha : a ∉ taggedAxes I) (ℓ : ℝ) : component ℓ x a = 0 := by
  have hh : a.1 ∉ I := fun h ↦ ha (mem_product.mpr ⟨h,mem_univ _⟩)
  simp [component,hx _ hh]

theorem carried.free_eq {I : Finset (Fin N)} {x : Config N} (hx : carried I x) (ℓ : ℝ) :
    free ℓ x = ∑ a ∈ taggedAxes I, component ℓ x a ^ 2 := by
  rw [free_components]
  exact (sum_subset (subset_univ _) (fun a _ ha ↦ by simp [hx.zero ha])).symm

theorem Ground.carried_form (h : Ground b ψ) (I : Finset (Fin b.N))
    (s : Finset ι) {u : ι → Config b.N} (hu : ∀ i ∈ s, carried I (u i)) (c : ι → ℝ) :
    shiftForm b.side (form b.side ψ) (probe s u c ψ) (probe s u c ψ) =
      ∑ a ∈ taggedAxes I, mass (probe s u (fun i ↦ c i * component b.side (u i) a) ψ) := by
  rw [h.probe_form]
  refine (sum_subset (subset_univ _) (fun a _ ha ↦ ?_)).symm
  have he : probe s u (fun i ↦ c i * component b.side (u i) a) ψ = 0 := by
    exact sum_eq_zero fun i hi ↦ by simp [(hu i hi).zero ha]
  simp [he,mass]

def marginalCost (k : ℕ) : ℝ := 2 * k * (packetCost + 1/2)

theorem Ground.marginal (h : Ground b ψ) (hl : 1 ≤ b.side) (I : Finset (Fin b.N))
    (s : Finset ι) {u : ι → Config b.N} (hu : ∀ i ∈ s, carried I (u i)) (c : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, c i*c j * free b.side (u j-u i) *
        dot (move (u i) ψ) (move (u j) ψ) +
      2 * (∑ a ∈ taggedAxes I, mass (probe s u c (momentum b.side a ψ))) ≤
      marginalCost I.card * mass (probe s u c ψ) := by
  have hf := h.1.probe s u c
  have hb := h.bottom.tags hl hf I
  have ht : ∑ i ∈ I, labelKinetic b.side i (probe s u c ψ) =
      ∑ a ∈ taggedAxes I, mass (momentum b.side a (probe s u c ψ)) := by
    simp only [taggedAxes,sum_product,hf.partial_mass]
  rw [ht,h.carried_form I s hu c] at hb
  have he :
      (∑ i ∈ s, ∑ j ∈ s, c i*c j * free b.side (u j-u i) *
        dot (move (u i) ψ) (move (u j) ψ)) =
      ∑ a ∈ taggedAxes I, -4 * dot (probe s u c (momentum b.side a ψ))
        (probe s u (fun i ↦ c i * component b.side (u i) a) ψ) := by
    simp only [← h.probe_cross]
    rw [sum_comm (s := taggedAxes I)]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [sum_comm (s := taggedAxes I)]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [((hu j hj).sub (hu i hi)).free_eq]
    simp only [mul_sum,sum_mul]
  rw [he]
  simp only [probe_momentum,mass_sub ((h.eigen.regular.momentum _).probe s u c)
    (h.1.probe s u _),sum_add_distrib,sum_sub_distrib,← mul_sum] at hb ⊢
  unfold marginalCost
  linear_combination 2 * hb

end CoulombBEC
