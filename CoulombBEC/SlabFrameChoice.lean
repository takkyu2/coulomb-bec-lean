module

public import CoulombBEC.SlabFrame

/-!
# Matching the three detecting segments with frame displacements
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {n k : ℕ} [NeZero n]

theorem grid_point (i : Fin 3) (r : ℕ) :
    meshSite (Pi.single i (r:ZMod n)) = gridLine n i r := by
  funext a
  change ZMod.toAddCircle ((Pi.single i (r:ZMod n) : Cell n) a) = _
  by_cases h : a = i
  · subst a
    simp only [gridLine,Pi.single_eq_same]
    rw [← Int.cast_natCast,ZMod.toAddCircle_intCast,Int.cast_natCast]
  simp [Pi.single_eq_of_ne h,gridLine]

theorem frame_exists (hn : 96 ≤ n) (hk : 24*width k ≤ n) (i : Fin 3)
    {r : ℕ} (hr : r ≤ n/24) :
    ∃ (m : ℕ) (P : Frame n m k), meshSite P.offset = slabOffset n i r := by
  let h := slabStart n + if i = 0 then r else 0
  have hb : 6 * width k ≤ h := by unfold h slabStart; omega
  have hp : 0 < h := by have := (dims k).1; omega
  have hs : h ≤ n/2 := by unfold h slabStart; split <;> omega
  have hh : 6*r ≤ h := by unfold h slabStart; omega
  let P : Frame n (h-1) k := ⟨by omega,by omega,fun a ↦ if i = a.succ then r else 0,
    fun _ ↦ by split <;> omega⟩
  refine ⟨_,P,?_⟩
  rw [slabOffset,← grid_point,← grid_point,← map_add]
  congr 1
  have he : h-1+1 = h := by omega
  funext a
  simp only [Frame.offset,P,he,h]
  fin_cases i <;> fin_cases a <;> simp [add_comm]

end Sway

end CoulombBEC
