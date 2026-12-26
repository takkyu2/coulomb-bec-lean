module

public import CoulombBEC.LongitudinalDistance

/-!
# Any two sampled lane outputs share their longitudinal scale
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Detour

variable {n m : ℕ} [NeZero n] {b : Box} {g : Gate}

theorem longitudinal (h : g.Grid b n) (L M : Lane n m) (d f : Detour n m)
    (i k : ℕ) (hi : i ≤ m+1) (hk : k ≤ m+1) :
    (Nat.dist i k:ℝ) ≤ spatial b (meshSite (d.cell L i)) (meshSite (f.cell M k)) := by
  have he := lower_cell b.side_pos h.one (d.cell L i) (f.cell M k) 0
  rw [cell_axis,cell_axis,one_mul] at he
  refine le_trans ?_ he
  rcases le_total k i with h|h
  · rw [Nat.dist_eq_sub_of_le_right h,axisGap.segment h (hi.trans L.size)]
  rw [Nat.dist_eq_sub_of_le h,axisGap.symm,axisGap.segment h (hk.trans M.size)]

def curve (h : g.Grid b n) (L : Lane n m) (d : Detour n m) : Curve b g.tube m where
  loc i := meshSite (d.cell L i)
  pace := g.tube_large
  lower := longitudinal h L L d d
  step i hi := by
    have he := upper_cell b.side_pos h.high (by norm_num : (0:ℝ) ≤ 4)
      (a:=d.cell L i) (c:=d.cell L (i+1)) (fun k ↦ by exact_mod_cast d.cell_step L i hi k)
    refine he.trans ?_
    unfold Gate.tube
    linarith only [g.pitch_large]

theorem together (h : g.Grid b n) (L M : Lane n m) (d f : Detour n m) :
    (d.curve h L).Together (f.curve h M) :=
  longitudinal h L M d f

theorem lift_displacement (h : g.Grid b n) (L : Lane n m) (d : Detour n m) (i : ℕ) :
    spatial b (meshSite (L.lifted i 0)) ((d.curve h L).loc i) ≤ g.tube * d.rise i := by
  have he (k) : (axisGap (L.lifted i 0 k) (d.cell L i k):ℝ) ≤ d.rise i := by
    change (axisGap (L.lifted i 0 k) (L.lifted i (d.rise i) k) : ℝ) ≤ _
    apply Nat.cast_le.mpr
    fin_cases k
    · exact (axisGap.zero _).le.trans (Nat.zero_le _)
    · change axisGap (L.trace i 0 + ((0:ℕ):ZMod n)) (L.trace i 0 + d.rise i) ≤ _
      rw [add_comm,add_comm (L.trace i 0),axisGap.shift,← axisGap.near_iff]
      exact ⟨(d.rise i:ℤ),by simp,by simp⟩
    exact (axisGap.zero _).le.trans (Nat.zero_le _)
  refine (upper_cell b.side_pos h.high (Nat.cast_nonneg _) he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold Gate.tube
  linarith only [g.pitch_large]

end Detour

end CoulombBEC
