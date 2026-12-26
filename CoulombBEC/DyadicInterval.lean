module

public import CoulombBEC.TimeRange
public import CoulombBEC.SiteRadius

/-!
# All dyadic subintervals of a sampled trajectory
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {D T : ℕ} {ℓ r : ℝ}

abbrev ClockBlock (D : ℕ) := Σ j : Fin (D+1), Fin (2^j.val)

def ClockBlock.level (e : ClockBlock D) := e.1.val
def ClockBlock.steps (e : ClockBlock D) : ℕ := 2^(D - e.level)

theorem ClockBlock.partition (e : ClockBlock D) :
    2^e.level * e.steps = 2^D := by
  rw [steps,level,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ e.1.isLt)]

def ClockBlock.time (e : ClockBlock D) (h : T = 2^D) : TimeRange T :=
  let hr : (e.2.val+1)*e.steps ≤ T := by
    rw [h,← e.partition]
    exact Nat.mul_le_mul_right e.steps e.2.isLt
  let hp := Nat.mul_le_mul_right e.steps (Nat.le_succ e.2.val)
  ⟨⟨e.2.val*e.steps,Nat.lt_succ_of_le (hp.trans hr)⟩,⟨(e.2.val+1)*e.steps,Nat.lt_succ_of_le hr⟩,hp⟩

theorem ClockBlock.duration (e : ClockBlock D) (h : T = 2^D) :
    (∑ i : Fin T, if (e.time h).active i then (1:ℝ) else 0) = T / (2:ℝ)^e.level := by
  rw [TimeRange.count]
  change (((e.2.val+1)*e.steps : ℕ):ℝ) - (↑(e.2.val * e.steps):ℝ) = _
  have hh : (2:ℝ)^e.level * e.steps = T := by exact_mod_cast e.partition.trans h.symm
  rw [eq_div_iff (by positivity)]
  push_cast
  linarith only [hh]

def clockScale (j : ℕ) : ℝ := (3/4:ℝ)^j / 32
def tripScale (j : ℕ) : ℝ := if j = 0 then 1/128 else clockScale j

theorem tripScale_bounds (j : ℕ) :
    clockScale j / 4 ≤ tripScale j ∧ tripScale j ≤ clockScale j := by
  by_cases hj : j = 0
  · norm_num [hj,tripScale,clockScale]
  · rw [tripScale,ite_eq_right hj]
    have : 0 < clockScale j := by unfold clockScale; positivity
    exact ⟨by linarith,le_rfl⟩

def ShortTrip (ℓ : ℝ) (h : T = 2^D) (y : Fin (T+1) → Site) :=
  ∀ e : ClockBlock D, siteRadius ℓ (y (e.time h).r - y (e.time h).l) ≤ tripScale e.level

theorem ShortTrip.ends {h : T = 2^D} {y : Fin (T+1) → Site} (hy : ShortTrip ℓ h y) :
    siteRadius ℓ (y (Fin.last T) - y 0) ≤ 1/128 := by
  let e : ClockBlock D := ⟨0,⟨0,by simp⟩⟩
  have hh := hy e
  have hl : (e.time h).l = 0 := by ext; simp [ClockBlock.time,e]
  have hr : (e.time h).r = Fin.last T := by
    ext
    change (0+1)*2^(D-0) = T
    simpa using h.symm
  rw [hl,hr] at hh
  exact hh

end CoulombBEC
