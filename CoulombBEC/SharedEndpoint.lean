module

public import CoulombBEC.DistinctEndpoints

/-!
# A shared tag is charged to a different label in the last interior cell
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

namespace Transit

open Turn

variable {g : Gate} {K : ℝ} {n m : ℕ} [NeZero n] {Y : j.Point}
    {p q : Move b.N j.Vertex} {x : j.Tracks} (P Q : j.Transit g K n m)

variable [NeZero m]

variable (h : j.Usable E g K n)

include h

theorem duplicate (hs : P.squareActive Q E Y p q) (he : p.1 = q.1) :
    P.double Q E Y p q ≤ P.repaid Q E Y p q := by
  obtain ⟨⟨x,hp⟩,y,hq⟩ := hs
  have ha := P.cluster hp
  have hu := Q.cluster hq
  have hb := P.quote_bound Q h ha hu
  have hz (Z : j.Point) : j.flux E Z (j.leading p.1 q.1) = 0 := by
    simp [flux,leading,he]
  simp only [hz,zero_add,show (p.1 = q.1) = True by simp [he],mul_sum] at hb
  rw [repaid,flag_yes he,one_mul,mul_sum]
  apply hb.trans
  apply (sum_le_sum (P.common_payment Q h (P.enabled hp) (Q.enabled hq) ha hu he)).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
    mul_nonneg (P.repeat_nn Q h.pos) (P.common_nn Q h ..)

theorem entry_bound (Y : j.Point) (p q : Move b.N j.Vertex) :
    P.double Q E Y p q ≤ P.principal Q E Y p q +
      (P.normal Q E Y p q + P.repaid Q E Y p q) := by
  rw [← add_assoc]
  have hf := add_nonneg (P.principal_nn Q h Y p q) (P.normal_nn Q h Y p q)
  have hg := P.repaid_nn Q h Y p q
  by_cases hs : P.squareActive Q E Y p q
  · by_cases he : p.1 = q.1
    · exact (P.duplicate Q h hs he).trans (le_add_of_nonneg_left hf)
    exact (P.distinct Q h hs he).trans (le_add_of_nonneg_right hg)
  rw [P.inactive Q hs]
  exact add_nonneg hf hg

end Transit

end PathGrid

end CoulombBEC
