module

public import CoulombBEC.PeriodicDetours

/-!
# Comparison of two minimal detours by testing only at the lower of their heights
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof

variable {b t : ℕ} {P Q : Field b} {H : ZMod b → ℕ}

theorem climb_le (hp : Capped P t) (hh : Lipschitz H)
    (he : ∀ i, P (i,H i) → level P t i ≤ H i)
    {i : ZMod b} {l d : ℕ} (hd : Climb P d i l) : l ≤ H i := by
  induction d generalizing i l with
  | zero => rw [climb_start] at hd; omega
  | succ d ih =>
    have hv := level_ge hp hd
    rw [climb_step] at hd
    rcases hd with ⟨m,rfl,hm,ha⟩|ha|ha
    · have hn := ih ha
      by_cases h : m = H i
      · exact hv.trans (he _ (h ▸ hm))
      omega
    · have := ih ha
      have := (hh i).2
      omega
    have := ih ha
    have := hh.step (prev i).rev
    omega

theorem level_le (hp : Capped P t) (hh : Lipschitz H)
    (he : ∀ i, P (i,H i) → level P t i ≤ H i) (i : ZMod b) :
    level P t i ≤ H i := by
  obtain ⟨_,hd⟩ := attained P t i
  exact climb_le hp hh he hd

theorem level_mono (hp : Capped P t) (hq : Capped Q t)
    (he : ∀ i, P i → Q i) (i : ZMod b) : level P t i ≤ level Q t i :=
  level_le hp (ramp hq) (fun k h ↦ False.elim (safe hq k (he _ h))) i

theorem level_minimal (hp : Capped P t) (hh : Lipschitz H) (he : ∀ i, ¬P (i,H i))
    (i : ZMod b) : level P t i ≤ H i :=
  level_le hp hh (fun k hk ↦ False.elim (he k hk)) i

theorem Lipschitz.bound (h : Lipschitz H) {i j : ZMod b} {r : ℕ}
    (hn : Near r i j) : H i ≤ H j + r := by
  obtain ⟨a,ha,rfl⟩ := hn
  rw [abs_le] at ha
  induction r generalizing a with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ r ih =>
    by_cases hp : 0 < a
    · have he := ih (a-1) (by omega)
      have hu := (h (i+(↑(a-1):ZMod b))).1
      rw [Int.cast_sub,Int.cast_one,← add_sub_assoc,sub_add_cancel] at hu
      rw [Int.cast_sub,Int.cast_one] at he
      rw [← add_sub_assoc] at he
      omega
    by_cases h0 : a = 0
    · simp [h0]
    have he := ih (a+1) (by omega)
    rw [Int.cast_add,Int.cast_one,← add_assoc] at he
    have hu := (h (i+(a:ZMod b))).2
    omega

end Roof

end CoulombBEC
