module

public import CoulombBEC.CenterTally

/-!
# Summing the four actual local field allowances over any prescribed levels
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

def Gate.pathRate (g : Gate) (τ : ℝ) :=
  transferRate g.tube g.tube (movementPrice g.tube g.pairLevel) τ

theorem Gate.pathRate_ge (g : Gate) (τ : ℝ) : 1 ≤ g.pathRate τ := transferRate_one ..

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ}

def loadAt (j : PathGrid b τ) (g : Gate) (p : j.Path) (z : Site) :=
  g.pathRate τ * (1+j.burden g.t z p)

theorem loadAt_pos (hτ : 0 < τ) (g : Gate) (p : j.Path) (z : Site) :
    0 < j.loadAt g p z :=
  mul_pos (zero_lt_one.trans_le (g.pathRate_ge τ))
    (add_pos_of_pos_of_nonneg zero_lt_one (j.burden_nn hτ _ _ _))

theorem Pairing.allow_total (X : j.Pairing) (g : Gate) (hτ : 0 < τ)
    (p : j.Path) (U : Finset (Fin b.N)) :
    (∑ i ∈ U, X.tariff g.t (g.pathRate τ) p i) ≤
      4*(∑ i ∈ U, j.loadAt g p (X.center i)) + 2*(j.loadAt g p X.z + j.loadAt g p X.w) := by
  let F := j.loadAt g p
  have hn (z) : 0 ≤ F z := (loadAt_pos hτ g p z).le
  have ha := tally_update U F hn X.center X.one.tag X.z
  have hb := tally_update U F hn X.center X.two.tag X.w
  have hc := tally_update U F hn (Function.update X.center X.one.tag X.z)
    (X.one.other X.two) X.w
  simp only [tariff,sum_add_distrib]
  change ((∑ i ∈ U, F (Function.update X.center X.one.tag X.z i)) +
    (∑ i ∈ U, F (Function.update X.center X.two.tag X.w i))) +
    ((∑ i ∈ U, F (X.center i)) +
      (∑ i ∈ U, F (Function.update (Function.update X.center X.one.tag X.z)
        (X.one.other X.two) X.w i))) ≤
       4*(∑ i ∈ U, F (X.center i)) + 2*(F X.z + F X.w)
  linarith only [ha,hb,hc]

end PathGrid

namespace PathGrid.Crossing

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {n m : ℕ} [NeZero n] [NeZero m]
  {g : Gate} {Y : j.Point} {l : Fin b.N → ℕ} {x y : j.Tracks}
  (C D : j.Crossing g Y n m) (d f : Detour n m)

variable {r : (C.seats d).Pick} {s : (D.seats f).Pick}
  (h : (C.seats d).Ranked r l) (k : (D.seats f).Ranked s l)

def payment (p : j.Path) (A : Finset (Fin m)) :=
  (C.route d).both (D.route f) (j.loadAt g p) A

omit [NeZero m] in
theorem payment_nn (hτ : 0 < τ) (p : j.Path) (A : Finset (Fin m)) :
    0 ≤ C.payment D d f p A :=
  Curve.both_nn _ _ (fun z ↦ (loadAt_pos hτ _ p z).le) A

theorem tariff_bound (hτ : 0 < τ) (p : j.Path)
    {U : Finset (Fin b.N)} (hu : U ⊆ (C.duo D d f h k).labels)
    {A : Finset (Fin m)} (ha : ∀ i ∈ U, l i = m+1 ∨ ∃ v ∈ A, l i = v.val+1) :
    (∑ i ∈ U, (C.duo D d f h k).tariff g.t (g.pathRate τ) p i) ≤
      10 * C.payment D d f p A := by
  let F := j.loadAt g p
  have hn (z) : 0 ≤ F z := (loadAt_pos hτ g p z).le
  refine ((C.duo D d f h k).allow_total g hτ p U).trans ?_
  have he := C.center_tally D d f h k hn hu ha
  change 4*(∑ i ∈ U, F ((C.duo D d f h k).center i)) +
    2*(F (meshSite C.lane.entry) + F (meshSite D.lane.entry)) ≤ 10*(C.route d).both (D.route f) F A
  rw [← C.start_eq d,← D.start_eq f,Curve.both]
  rw [Curve.both] at he
  linarith only [he,(C.route d).ends hn A,(D.route f).ends hn A,
    hn ((C.route d).loc 0),hn ((D.route f).loc 0),
    hn ((C.route d).loc (m+1)),hn ((D.route f).loc (m+1))]

end PathGrid.Crossing

end CoulombBEC
