module

public import CoulombBEC.MeshIndex

/-!
# Counting measure identities for any equivariant finite partition of Haar space
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {X A : Type} [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)]
    [AddCommGroup X] [AddCommGroup A] [Fintype A] {q : X → A} {ι : A →+ X}

structure HaarMesh (q : X → A) (ι : A →+ X) : Prop where
  fiber : ∀ j, MeasurableSet {x | q x = j}
  shift : ∀ x j, q (x + ι j) = q x + j

variable {m N : ℕ} [NeZero m]

theorem site_mesh (m : ℕ) [NeZero m] : HaarMesh (meshIndex m) meshSite :=
  ⟨meshIndex_meas,meshIndex_add⟩

theorem configuration_mesh (m N : ℕ) [NeZero m] :
    HaarMesh (meshLabels (N:=N) m) meshConfig :=
  ⟨meshLabels_meas,meshLabels_add⟩

variable {E : Type} [NormedAddCommGroup E]

theorem HaarMesh.lp (h : HaarMesh q ι) (f : A → E) (p : ENNReal) :
    MemLp (fun x ↦ f (q x)) p volume := by
  classical
  let a := fun j ↦ {x | q x = j}.indicator (fun _ ↦ f j)
  have he (x : X) : f (q x) = ∑ j, a j x := by
    simp [a,Set.indicator]
  simp_rw [he]
  exact memLp_finsetSum _ (f:=a) fun j _ ↦ MemLp.indicator
    (h.fiber j).nullMeasurableSet (memLp_const _)

theorem HaarMesh.int (h : HaarMesh q ι) (f : A → E) : Integrable (fun x ↦ f (q x)) volume :=
  (h.lp f 1).integrable le_rfl

variable [MeasurableAdd X] [(volume : Measure X).IsAddRightInvariant]

theorem HaarMesh.mean (h : HaarMesh q ι) (f : A → ℝ) :
    (∫ x, f (q x)) = univ.expect f := by
  have hh (j : A) : (∫ x, f (q x + j)) = ∫ x, f (q x) := by
    simpa only [h.shift] using integral_add_right_eq_self (μ:=volume)
      (fun x ↦ f (q x)) (ι j)
  have hs (x : X) : (∑ j, f (q x + j)) = ∑ j, f j :=
    Equiv.sum_comp (Equiv.addLeft (q x)) f
  have hi := integral_finsetSum univ (f:=fun j x ↦ f (q x + j)) (μ:=volume)
    (fun j _ ↦ h.int (fun a ↦ f (a+j)))
  simp only [hh,hs,integral_const,probReal_univ,one_smul,sum_const,card_univ,nsmul_eq_mul] at hi
  rw [expect_eq_sum_div_card,card_univ,eq_div_iff (by positivity : (Fintype.card A:ℝ) ≠ 0),
    mul_comm]
  exact hi.symm

end CoulombBEC
