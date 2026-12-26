module

public import CoulombBEC.RestingLevels

/-!
# A fixed representative for the marked heights makes the field cost independent of the measured path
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

open Roof

def fixed (U : Finset (Node n)) (z : Pair.Code U) (F : Site → ℝ) (A : Finset (Fin m)) :=
  C.tally C.still F A + C.tally (C.decode U z) F (mask m U)

theorem fixed_nn (U : Finset (Node n)) (z : Pair.Code U)
    {F : Site → ℝ} (hn : ∀ a, 0 ≤ F a) (A : Finset (Fin m)) :
    0 ≤ C.fixed U z F A :=
  add_nonneg (Curve.both_nn _ _ hn A) (Curve.both_nn _ _ hn (mask m U))

theorem fixed_mono (U : Finset (Node n)) (z : Pair.Code U)
    {F : Site → ℝ} (hn : ∀ a, 0 ≤ F a) {A B : Finset (Fin m)} (ha : A ⊆ B) :
    C.fixed U z F A ≤ C.fixed U z F B :=
  add_le_add_left (Curve.both_mono _ _ hn _ ha) _

variable {C}

theorem Printed.tally {A : Finset (Fin m)} (h : C.Printed r A U)
    {F : Site → ℝ} (hn : ∀ a, 0 ≤ F a) :
    C.tally r F A ≤ C.fixed U ((encoder n m).sign U r) F A := by
  let d := C.decode U ((encoder n m).sign U r)
  have he (i : Fin m) (hi : i ∈ A ∩ mask m U) :
      C.sampled r F (i.val+1) = C.sampled d F (i.val+1) := by
    have hc := marked_match (C.decode_sign U r).symm (mem_inter.mp hi).2
    obtain ⟨ha,hb⟩ := same_cost (C:=C) (r:=r) (s:=d) i hc
    rw [sampled,sampled,ha,hb]
  have hf (i : Fin m) (hi : i ∈ A \ mask m U) :
      C.sampled r F (i.val+1) = C.sampled C.still F (i.val+1) := by
    obtain ⟨ha,hb⟩ := same_cost (C:=C) (r:=r) (s:=C.still) i
      (h i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
    rw [sampled,sampled,ha,hb]
  have hh : (∑ i ∈ A ∩ mask m U, C.sampled r F (i.val+1)) ≤ C.tally d F (mask m U) := by
    rw [sum_congr rfl he,C.tally_eq]
    exact le_add_of_nonneg_of_le (add_nonneg (C.sampled_nn d hn _) (C.sampled_nn d hn _))
      (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ C.sampled_nn d hn _)
  rw [fixed,C.tally_eq,C.tally_eq C.still,C.endpoints r _ _ (Or.inl rfl),
    C.endpoints r _ _ (Or.inr rfl),← sum_inter_add_sum_sdiff A (mask m U),
    sum_congr rfl hf,add_comm (∑ i ∈ A ∩ mask m U, _),← add_assoc]
  exact add_le_add (add_le_add_right (sum_le_sum_of_subset_of_nonneg sdiff_subset
    fun _ _ _ ↦ C.sampled_nn C.still hn _) _) hh

end Corridor

end CoulombBEC
