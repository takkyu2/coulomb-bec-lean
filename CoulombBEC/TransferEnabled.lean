module

public import CoulombBEC.TransferLanes

/-!
# Every nonzero accepted transfer enforces all three population ceilings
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

theorem term_zero {E : ℝ} (h : P.fee Y p = 0) :
    P.term E Y p x = 0 := by simp [term,h]

theorem cluster {E : ℝ} (h : P.term E Y p x ≠ 0) :
    P.fee Y p ≠ 0 := mt (P.term_zero (E:=E) (x:=x)) h

theorem enabled {E : ℝ} (h : P.term E Y p x ≠ 0) : P.ready Y := by
  have hp := P.cluster h
  let C := P.crossing hp
  have he : C.score E x ≠ 0 := by
    rw [term,dite_eq_left hp] at h
    exact right_ne_zero_of_mul h
  have hh : ∃ (d : Detour n m) (y : j.Tracks), C.lane.chosen g j Y d y := by
    by_contra! hb
    apply he
    exact sum_eq_zero fun d _ ↦ C.output_zero (not_exists.mpr (hb d)) E x
  obtain ⟨d,y,hd⟩ := hh
  have ht := (C.stock d hd (Seats.finalSlot m)).cap
  change (( (C.seats d).pool (Seats.finalSlot m)).card:ℝ) ≤ _ at ht
  rw [C.last_pool] at ht
  exact ⟨hd.1.start.cap,hd.1.finish.cap,ht⟩

omit [NeZero m] in
theorem cap_start (hd : 1 ≤ b.density) (hk : 0 ≤ K) (h : P.ready Y) (p : Move b.N j.Vertex) :
    P.cap Y p = P.fee Y p := by
  rw [cap,limited,flag_yes (P.output.initial hd hk h.2.1),
    flag_yes (P.input.next hd hk h.1 p),one_mul,mul_one]
  rfl

omit [NeZero m] in
theorem cap_next (hd : 1 ≤ b.density) (hk : 0 ≤ K) (h : P.ready Y)
    (hne : p.1 ≠ q.1) :
    P.cap (change Y p) q = P.fee Y q := by
  rw [cap,limited,flag_yes (P.output.next hd hk h.2.1 p),
    flag_yes (P.input.pair hd hk h.1 p q),one_mul,mul_one,Turn.toll,fixed hne.symm]
  rfl

omit [NeZero m] in
theorem agree (h₁ : P.fee Y p ≠ 0) (h₂ : Q.fee Y q ≠ 0) (h : p.1 = q.1) :
    P.lane.exitCell = Q.lane.exitCell := by
  have he := P.target h₁
  rw [h] at he
  exact P.grid.same he (Q.target h₂)

end Transit

end PathGrid

end CoulombBEC
