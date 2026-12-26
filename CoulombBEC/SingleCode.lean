module

public import CoulombBEC.PrincipalTerm

/-!
# Summing over the hit sets for a fixed pair of possible routes
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

open Roof Corridor

variable {p : j.Path} {U : Finset (Roof.Node n)} {u : j.Tracks}

theorem dual_zero (a : Fin b.N) (hp : ¬ C.Possible D d f u) : C.dual D d f a u = 0 := by
  simp only [dual,jointOutput,multiplier,flag,ite_eq_right hp,zero_mul,sum_const_zero]

theorem code_bound (hτ : 0 < τ) (hg : g.Scale b) (a : Fin b.N)
    (hp : C.Possible D d f u) (hu : (C.corridor D).Recorded (C.reconstructed D a u) U)
    (hv : ∀ v ∈ U, 0 < v.2) :
    C.dual D d f a u ≤ flag (U = ∅) * j.leading C.tag D.tag u +
      C.extra D * (C.corridor D).residueSum (C.tag = D.tag) U ((encoder n m).sign U (d,f))
        (C.reconstructed D a u) := by
  let A := C.corridor D
  let p := C.reconstructed D a u
  let z := (encoder n m).sign U (d,f)
  let S := C.nearSet D d f
  have hr := (C.recoverable D d f hg a hp).below
  have hw := g.inverse_pos b
  have ht := sum_le_sum (s:=S.powerset) fun H hh ↦
    C.term D d f hτ hu hr hv (mem_powerset.mp hh) u
  simp only [dual,jointOutput,multiplier,flag_yes hp,one_mul]
  rw [sum_add_distrib,← mul_sum] at ht
  refine ht.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (C.extra_pos D).le))
  · have he : (∅ : Finset (Fin m)) ∈ S.powerset := mem_powerset.mpr (empty_subset _)
    rw [sum_eq_single_of_mem ∅ he,flag,ite_eq_left rfl,one_mul]
    intro H _ hne
    rw [flag,ite_eq_right hne,zero_mul]
  unfold residueSum
  have hsub : S ⊆ A.zone U := by
    simpa only [S,A,nearSet,route,Corridor.band,Corridor.left,Corridor.right,corridor] using hu.band hr
  have he : S.powerset ⊆ (A.zone U).powerset :=
    fun _ hh ↦ mem_powerset.mpr ((mem_powerset.mp hh).trans hsub)
  exact sum_le_sum_of_subset_of_nonneg he fun _ _ _ ↦
    mul_nonneg (A.residue_nn _ hτ _ z _ p) (by positivity)

end PathGrid.Crossing

end CoulombBEC
