module

public import CoulombBEC.DisplacementRisk

/-!
# Outside the exceptional columns, ambiguity requires zero displacement
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Corridor

variable {b : Box} {n m : ℕ} [NeZero n] {g : Gate} {τ : ℝ}
    {j : PathGrid b τ} {Y : j.Point} {x : j.Tracks} {p : j.Path}
    {d f : Detour n m} {r : Rides n m} {U : Finset (Roof.Node n)}
    (C : Corridor g b n m)

def Below (r : Rides n m) (p : j.Path) :=
  ∀ i : Fin m, r.1.level i.val ≤ C.height p i ∧ r.2.level i.val ≤ C.height p i

theorem distance_room {i : Fin m} (hh : 0 < C.height p i)
    (hn : ¬ C.exceptional p i.val) :
    g.fringe + 2*g.tube + 4*g.tube*C.height p i < C.sep C.still (i.val+1) := by
  have he := C.distant hh hn
  unfold Gate.leeway at he
  have hu : (1:ℝ) ≤ C.height p i := by exact_mod_cast hh
  have hf := mul_le_mul_of_nonneg_left hu g.fringe_pos.le
  have hg := mul_le_mul_of_nonneg_left hu (zero_le_one.trans g.tube_large)
  linarith only [he,hu,hf,hg]

theorem remote (hr : C.Below r p) {i : Fin m} (hh : 0 < C.height p i)
    (hn : ¬ C.exceptional p i.val) :
    g.fringe+2*g.tube < C.sep r (i.val+1) := by
  have ht := g.tube_large
  have he := C.sep_shift r i (hr i).1 (hr i).2
  linarith only [C.distance_room hh hn,he,mul_nonneg (zero_le_one.trans ht)
    (Nat.cast_nonneg (α:=ℝ) (C.height p i))]

theorem stable (hr : C.Below r p) {i : Fin m} (hn : ¬ C.exceptional p i.val) :
    decay 2 (C.sep r (i.val+1)) ≤ 4*decay 2 (C.sep C.still (i.val+1)) := by
  rw [show (4:ℝ) = 2^2 by norm_num]
  apply decay.scale 2 (C.sep_nn ..) (C.sep_nn ..)
  have he := C.sep_shift r i (hr i).1 (hr i).2
  rcases Nat.eq_zero_or_pos (C.height p i) with e | e
  · rw [e,Nat.cast_zero,mul_zero] at he
    linarith only [he,C.sep_nn r (i.val+1)]
  linarith only [C.distance_room e hn,he,g.fringe_pos,g.tube_large]

theorem rest (hr : C.Below r p) {i : Fin m} (hn : ¬ C.exceptional p i.val)
    (hs : C.sep r (i.val+1) ≤ g.fringe + 2*g.tube) :
    r.1.level i.val = 0 ∧ r.2.level i.val = 0 := by
  have hz : C.height p i = 0 :=
    Nat.eq_zero_of_not_pos fun he ↦ not_lt_of_ge hs (C.remote hr he hn)
  have := hr i
  omega

include C in
theorem lift_offset (L : Lane n m) (i k : ℕ) :
    spatial b (meshSite (L.lifted i 0)) (meshSite (L.lifted i k)) ≤ g.tube*k := by
  have he (v) : (axisGap (L.lifted i 0 v) (L.lifted i k v):ℝ) ≤ k := by
    apply Nat.cast_le.mpr
    fin_cases v
    · exact (axisGap.zero _).le.trans (Nat.zero_le _)
    · change axisGap (L.trace i 0 + ((0:ℕ):ZMod n)) (L.trace i 0 + k) ≤ _
      rw [add_comm,add_comm (L.trace i 0),axisGap.shift,← axisGap.near_iff]
      exact ⟨(k:ℤ),by simp,by simp⟩
    exact (axisGap.zero _).le.trans (Nat.zero_le _)
  refine (upper_cell b.side_pos C.grid.high (Nat.cast_nonneg _) he).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold Gate.tube
  linarith only [g.pitch_large]

theorem disjoint {i : Fin m} (hh : 0 < C.height p i) (hn : ¬ C.exceptional p i.val)
    {a c : ℕ} (ha : a ≤ C.height p i) (hc : c ≤ C.height p i) :
    C.one.lifted (i.val+1) a ≠ C.two.lifted (i.val+1) c := by
  intro he
  have ht := zero_le_one.trans g.tube_large
  have hu := (C.lift_offset C.one (i.val+1) a).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) ht)
  have hv := (C.lift_offset C.two (i.val+1) c).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) ht)
  rw [he] at hu
  rw [spatial.flip] at hv
  have h' : C.sep C.still (i.val+1) ≤
      g.tube*C.height p i + g.tube*C.height p i := by
    refine (Curve.sep_le ..).trans ?_
    unfold Curve.gap left right still
    dsimp only
    rw [C.stay,C.stay]
    exact (spatial.tri b _ _ _).trans (add_le_add hu hv)
  linarith only [C.distance_room hh hn,h',g.fringe_pos,g.tube_large,
    mul_nonneg ht (Nat.cast_nonneg (α:=ℝ) (C.height p i))]

end Corridor

end CoulombBEC
