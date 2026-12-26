module

public import CoulombBEC.PinnedPath

/-!
# An exact common factor in the four bridge integrals
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} (j : PathGrid b τ)

def bundle (I : Finset (Fin b.N)) (B : Fin b.N → ℝ) (x : j.Tracks) :=
  ∏ i ∈ I, flag (j.activeTrack (B i) (x i))

def fixedFactor (E : ℝ) (I : Finset (Fin b.N)) (r : j.Path) (y : j.Point)
    (z : Fin b.N → Site) (a o : j.Point) (x : j.Tracks) :=
  (∏ i ∈ Iᶜ, j.pin (o i-a i) (x i)) * exp (-j.sharedAct E I r y z)

def passenger (I : Finset (Fin b.N)) (B : Fin b.N → ℝ) (r : j.Path) (y : j.Point)
    (z : Fin b.N → Site) (a o : j.Point) (i : Fin b.N) :=
  j.tubeLaw (B i) (o i-a i) (j.passengerField I i r y (o i) (z i))

theorem passenger_prod (I : Finset (Fin b.N)) (B : Fin b.N → ℝ) (r : j.Path) (y : j.Point)
    (z : Fin b.N → Site) (a o : j.Point) (x : j.Tracks) :
    (∏ i ∈ I, j.passenger I B r y z a o i (x i)) =
    (∏ i ∈ I, j.pin (o i-a i) (x i)) * j.bundle I B x *
      exp (-(∑ i ∈ I, j.fieldBill (j.passengerField I i r y (o i) (z i)) (x i))) := by
  simp only [passenger,tubeLaw,tubeBase,bundle,prod_mul_distrib,← sum_neg_distrib,exp_sum]

variable {j}
theorem Shares.factors {I : Finset (Fin b.N)} {r : j.Path} {o : j.Point} {x : j.Tracks}
    (h : j.Shares I (bringHome o x) r) (E : ℝ) (B : Fin b.N → ℝ)
    (y : j.Point) (z : Fin b.N → Site) (a : j.Point) :
    j.pinnedPath E a o x * j.bundle I B x =
    j.fixedFactor E I r y z a o x * (∏ i ∈ I, j.passenger I B r y z a o i (x i)) *
      exp (-j.jointAct I (bringHome o x) y) := by
  rw [pinnedPath,h.action E y z,← prod_mul_prod_compl I,j.passenger_prod,fixedFactor]
  have hn (v w : ℝ) : -(v+w) = -v + -w := by ring
  rw [hn,hn,exp_add,exp_add]
  ring

theorem fixedFactor_equal {I : Finset (Fin b.N)} {o o' a a' : j.Point} {x x' : j.Tracks}
    (ho : j.Frozen I o o') (ha : j.Frozen I a a') (hx : ∀ k ∉ I, x k = x' k)
    (E : ℝ) (r : j.Path) (y : j.Point) (z : Fin b.N → Site) :
    j.fixedFactor E I r y z a o x = j.fixedFactor E I r y z a' o' x' := by
  unfold fixedFactor
  congr 1
  exact prod_congr rfl fun k hk ↦ by
    have hn := mem_compl.mp hk
    rw [ho k hn,ha k hn,hx k hn]

theorem shares_home {I : Finset (Fin b.N)} {o o' : j.Point} {x x' : j.Tracks}
    (ho : j.Frozen I o o') (hx : ∀ k ∉ I, x k = x' k) :
    j.Shares I (bringHome o x) (bringHome o' x') := by
  intro t k hk
  rw [j.mid_home,j.mid_home,ho k hk,hx k hk]

end PathGrid

end CoulombBEC
