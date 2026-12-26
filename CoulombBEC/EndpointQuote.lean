module

public import CoulombBEC.PairQuote

/-!
# Using the two-crossing estimate at active sites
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

def squareActive (E : ℝ) (Y : j.Point) (p q : Move b.N j.Vertex) :=
  (∃ x, P.term E Y p x ≠ 0) ∧ (∃ x, Q.term E Y q x ≠ 0)

theorem inactive (hs : ¬P.squareActive Q E Y p q) : P.double Q E Y p q = 0 := by
  have ht : (fun x ↦ P.term E Y p x * Q.term E Y q x) = (fun _ ↦ 0) := by
    funext x
    by_contra he
    exact hs ⟨⟨x,left_ne_zero_of_mul he⟩,x,right_ne_zero_of_mul he⟩
  rw [double,ht]
  simp [flux]

theorem double_eq (E : ℝ) (ha : P.fee Y p ≠ 0) (hb : Q.fee Y q ≠ 0) :
    P.double Q E Y p q = P.fee Y p * Q.fee Y q * j.flux E Y
      (fun x ↦ (P.crossing ha).score E x * (Q.crossing hb).score E x) := by
  rw [double,← flux_scale]
  apply congrArg (j.flux E Y)
  funext x
  rw [term,term,dite_eq_left ha,dite_eq_left hb]
  ring

open scoped Classical in
theorem quote_bound (h : j.Usable E g K n) (ha : P.fee Y p ≠ 0) (hb : Q.fee Y q ≠ 0) :
    P.double Q E Y p q ≤ P.fee Y p * Q.fee Y q *
      ∑ i ∈ (if p.1 = q.1 then j.binAt Y g.radius P.stop else {q.1}),
        (j.flux E (change (change Y p) (i,q.2)) (j.leading p.1 q.1) +
          (if p.1 = q.1 then g.inverse b else 1) *
            P.bill Q E (p.1 = q.1) (change (change Y p) (i,q.2))) := by
  rw [P.double_eq Q E ha hb]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.fee_nn ..) (Q.fee_nn ..))
  have he := (P.crossing ha).score_product (Q.crossing hb) h.valid h.time h.side h.prepared
    h.scale.usable
  simp only [flux_add,flux_scale] at he
  exact he

end Transit

end PathGrid

end CoulombBEC
