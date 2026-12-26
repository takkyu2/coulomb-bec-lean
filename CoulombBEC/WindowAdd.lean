module

public import CoulombBEC.WindowNorm

/-!
# Many local potentials can be aggregated without a factor depending on their number
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ B C D : ℝ} {j : PathGrid b τ} {F : j.Vertex → ℝ}

theorem SpatialBound.scale {G : j.Vertex → ℝ}
    (hg : SpatialBound b.side C G) (D : ℝ) :
    SpatialBound b.side (D*C) (fun a ↦ D * G a) := by
  unfold SpatialBound at hg ⊢
  simp only [mul_pow,← mul_expect]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)

namespace WindowNorm

theorem scale (h : WindowNorm j B F C) (hd : 0 ≤ D) :
    WindowNorm j B (fun a ↦ D * F a) (D*C) := by
  refine ⟨mul_nonneg hd h.nonneg,?_,fun a ha ↦ by
    simpa only [mul_neg] using mul_le_mul_of_nonneg_left (h.below a ha) hd⟩
  have he : j.trimPotential B (fun a ↦ D * F a) = fun a ↦ D * j.trimPotential B F a := by
    funext a
    simp only [PathGrid.trimPotential,abs_mul,abs_of_nonneg hd,mul_ite,mul_zero]
  rw [he]
  exact SpatialBound.scale (j:=j) h.square D

theorem total {I : Type} {v : I → ℝ} {G : I → j.Vertex → ℝ} (s : Finset I)
    (h : ∀ i ∈ s, WindowNorm j B (G i) (v i)) :
    WindowNorm j B (fun a ↦ ∑ i ∈ s, G i a) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero j B
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun k hk ↦ h k (mem_insert_of_mem hk))

theorem assemble {v : Fin j.n → ℝ} {G : j.Background}
    (h : ∀ i, WindowNorm j B (G i) (v i)) (ht : (∑ i, timeSlice j.s i * v i) ≤ D) :
    j.Budget B G D := ⟨v,fun i ↦ (h i).nonneg,fun i ↦ (h i).square,
      fun i ↦ (h i).below,ht⟩

end WindowNorm

end CoulombBEC
