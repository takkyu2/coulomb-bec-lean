module

public import CoulombBEC.FixedExterior

/-!
# Discrete-time action at fixed floating reference centres
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ}
variable (j : PathGrid b τ)

def act (E : ℝ) (r : j.Path) :=
  ∑ t : Fin j.n, j.s * (cappedEnergy b j.cap (meshConfig (j.mid r t)) - E)

def sharedAct (E : ℝ) (I : Finset (Fin b.N)) (r : j.Path) (y : j.Point)
    (z : Fin b.N → Site) :=
  ∑ t : Fin j.n, j.s * (j.fixedPart I (j.mid r t) y z - E)

def dipoleAct (r : j.Path) (y : j.Point) (i k : Fin b.N) :=
  ∑ t : Fin j.n, j.s * j.remainderAt (j.mid r t) y i k

def jointAct (I : Finset (Fin b.N)) (r : j.Path) (y : j.Point) :=
  doubleLayer I (j.dipoleAct r y) / (4*b.density)

theorem dipoleAct_symm (r : j.Path) (y : j.Point) (i k : Fin b.N) :
    j.dipoleAct r y i k = j.dipoleAct r y k i := by
  refine sum_congr rfl fun t _ ↦ ?_
  exact congrArg (j.s * ·) (j.dipole_symm ..)

theorem jointAct_union {I J : Finset (Fin b.N)} (hd : Disjoint I J)
    (r : j.Path) (y : j.Point) :
    j.jointAct (I ∪ J) r y = j.jointAct I r y + j.jointAct J r y +
      (∑ i ∈ I, ∑ k ∈ J, j.dipoleAct r y i k) / (2*b.density) := by
  unfold jointAct
  rw [doubleLayer_union _ hd (j.dipoleAct_symm r y)]
  ring

theorem jointAct_time (I : Finset (Fin b.N)) (r : j.Path) (y : j.Point) :
    j.jointAct I r y =
      ∑ t : Fin j.n, j.s * (doubleLayer I (j.remainderAt (j.mid r t) y) / (4*b.density)) := by
  simp only [jointAct,doubleLayer,dipoleAct,← mul_div_assoc,← sum_div,mul_sum]
  congr 1
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]

theorem mid_home (o : j.Point) (x : j.Tracks) (t : Fin j.n) (i : Fin b.N) :
    j.mid (bringHome o x) t i = o i + j.tagPosition (x i) t := by
  rw [mid,home_eq,add_comm]
  rfl

variable {j}
theorem Shares.instant {I : Finset (Fin b.N)} {r : j.Path} {o : j.Point} {x : j.Tracks}
    (h : j.Shares I (bringHome o x) r) (y : j.Point) (z : Fin b.N → Site) (t : Fin j.n) :
    cappedEnergy b j.cap (meshConfig (j.mid (bringHome o x) t)) =
    j.fixedPart I (j.mid r t) y z +
      (∑ i ∈ I, j.passengerField I i r y (o i) (z i) t (j.tagPosition (x i) t)) +
      doubleLayer I (j.remainderAt (j.mid (bringHome o x) t) y) / (4*b.density) := by
  rw [j.decompose I _ y,← (h t).fixed y z,fixedPart]
  congr 1
  rw [add_assoc,← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ ↦ ?_)
  rw [← h.field y i,passengerField,exterior,← j.mid_home]
  ring

theorem Shares.action {I : Finset (Fin b.N)} {r : j.Path} {o : j.Point} {x : j.Tracks}
    (h : j.Shares I (bringHome o x) r) (E : ℝ) (y : j.Point) (z : Fin b.N → Site) :
    j.act E (bringHome o x) = j.sharedAct E I r y z +
      (∑ i ∈ I, j.fieldBill (j.passengerField I i r y (o i) (z i)) (x i)) +
      j.jointAct I (bringHome o x) y := by
  rw [j.jointAct_time]
  simp only [act,sharedAct,fieldBill]
  rw [sum_comm (s:=I),← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [h.instant y z t,← mul_sum]
  ring

end PathGrid

end CoulombBEC
