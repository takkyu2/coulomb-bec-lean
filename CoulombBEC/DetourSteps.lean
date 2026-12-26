module

public import CoulombBEC.CorridorScale

/-!
# The actual displaced cells have bounded steps and are aligned by the first coordinate
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Detour

variable {n m : ℕ} [NeZero n] {d f : Detour n m} {L M : Lane n m}

theorem rise_gap (d : Detour n m) {i : ℕ} (hi : i ≤ m) :
    axisGap (d.rise i:ZMod n) (d.rise (i+1)) ≤ 1 := by
  have he := d.rise_step i hi
  rw [← axisGap.near_iff]
  refine ⟨(d.rise (i+1):ℤ)-d.rise i,?_,?_⟩
  · rw [abs_le]; omega
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,add_sub_cancel]

theorem cell_step (d : Detour n m) (L : Lane n m) (i : ℕ) (hi : i ≤ m)
    (k : Fin 3) : axisGap (d.cell L i k) (d.cell L (i+1) k) ≤ 4 := by
  fin_cases k
  · change axisGap (i:ZMod n) (↑(i+1)) ≤ 4
    rw [Nat.cast_succ,← axisGap.near_iff]
    exact (Roof.next _).enlarge (by decide)
  · exact (axisGap.add _ _ _ _).trans (Nat.add_le_add (L.step _ hi 0) (d.rise_gap hi))
  exact (L.step _ hi 1).trans (by decide)

theorem index_eq {i k : ℕ} (hi : i ≤ m+1) (hk : k ≤ m+1) (he : d.cell L i = f.cell M k) :
    i = k := Lane.cast_distinct (hi.trans L.size) (hk.trans M.size) (congrFun he 0)

def inner (d : Detour n m) (L : Lane n m) (i : Fin m) := d.cell L (i.val+1)

theorem inner_eq {i k : Fin m} (he : d.inner L i = f.inner M k) : i = k :=
  Fin.ext (Nat.succ.inj (index_eq (Nat.succ_le_succ i.isLt.le) (Nat.succ_le_succ k.isLt.le) he))

theorem inner_exit_ne (d : Detour n m) (L M : Lane n m) (i : Fin m) :
    d.inner L i ≠ M.exitCell := by
  intro he
  rw [inner,← d.cell_exit] at he
  have := index_eq (by omega) le_rfl he
  omega

theorem inner_entry_ne (d : Detour n m) (L M : Lane n m) (i : Fin m) :
    d.inner L i ≠ M.entry := by
  intro he
  rw [inner,← d.cell_entry] at he
  have := index_eq (by omega) (by omega) he
  omega

end Detour

end CoulombBEC
