module

public import CoulombBEC.DriftSpeed
public import CoulombBEC.WindowHat

/-!
# Two equal transverse arrays a prescribed grid displacement apart
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

abbrev Square (k : ℕ) := Fin 2 → Fin (width k)
abbrev Tickets (k : ℕ) := Square k × Square k
abbrev Pick (m k : ℕ) := Tickets k × Draw (m+1)

theorem square_size (k : ℕ) : Fintype.card (Square k) = width k ^ 2 := by simp [Square]

structure Frame (n m k : ℕ) where
  size : m+1 ≤ n/2
  broad : 6 * width k ≤ m+1
  delta : Fin 2 → ℕ
  short : ∀ a, 6 * delta a ≤ m+1

namespace Frame

variable {n m k : ℕ} (P : Frame n m k)

def base (z : Square k) : Floor n := fun a ↦ (z a).val
def tip (z : Square k) : Floor n := fun a ↦ (z a).val + (P.delta a:ZMod n)
def origin (z : Square k) : Cell n := ![0, (base (n:=n) z) 0, (base (n:=n) z) 1]
def terminal (z : Square k) : Cell n := ![((m+1:ℕ):ZMod n), P.tip z 0, P.tip z 1]
def offset : Cell n := ![((m+1:ℕ):ZMod n),(P.delta 0:ZMod n),(P.delta 1:ZMod n)]

theorem terminal_eq (z : Square k) : P.terminal z = origin z + P.offset := by
  funext i
  fin_cases i <;> simp [terminal,origin,offset,tip,base]

include P in
theorem thin : width k ≤ n/2 := by have := P.broad; have := P.size; omega

variable [NeZero n]

include P in
theorem base_injective : Function.Injective (base (n:=n) (k:=k)) := by
  intro x y h
  funext a
  apply Fin.ext
  exact Lane.cast_distinct (lt_of_lt_of_le (x a).isLt P.thin).le
    (lt_of_lt_of_le (y a).isLt P.thin).le (congrFun h a)

theorem tip_injective : Function.Injective P.tip := by
  intro x y h
  apply P.base_injective
  funext a
  exact add_right_cancel (congrFun h a)

theorem terminal_injective : Function.Injective P.terminal := by
  intro x y h
  apply P.tip_injective
  funext a
  fin_cases a
  · exact congrFun h 1
  exact congrFun h 2

include P in
theorem origin_injective : Function.Injective (origin (n:=n) (k:=k)) := by
  intro x y h
  apply P.base_injective
  funext a
  fin_cases a
  · exact congrFun h 1
  exact congrFun h 2

end Frame

end Sway

end CoulombBEC
