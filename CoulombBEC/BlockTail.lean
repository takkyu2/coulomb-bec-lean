module

public import CoulombBEC.BlockExponent
public import CoulombBEC.WalkQuality
public import CoulombBEC.PathEvents

/-!
# Large displacements of a finite free track at one dyadic scale
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ s τ B L : ℝ} {m : ℕ+} {D T : ℕ}

def jumpMark (ℓ B : ℝ) (n : ℕ) (x : Site) := flag (B*tripScale n < siteRadius ℓ x)

def jumpAt (ℓ B : ℝ) (h : T = 2^D) (e : ClockBlock D) (x : Fin T → Cell m.val) :=
  jumpMark ℓ B e.level (meshSite (originTrack x (e.time h).r - originTrack x (e.time h).l))

theorem atom_nn {A : Type} [Fintype A] [AddCommGroup A] [DecidableEq A] (a : A) :
    0 ≤ atom a := by unfold atom; split <;> positivity

theorem ClockBlock.length_bounds (e : ClockBlock D) (h : T = 2^D) :
    0 < e.steps ∧ e.steps ≤ T := by
  refine ⟨by unfold steps; positivity, ?_⟩
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans_eq (e.partition.trans h.symm)

theorem block_tail (hl : 0 < ℓ) (hs : 0 < s) (h : T = 2^D) (ht : T*s = τ)
    (hτ : 0 < τ) (hb : 1 ≤ B) (hu : 131072*L*τ ≤ 1) (e : ClockBlock D)
    (ha : Resolved ℓ s m T) :
    (𝔼 a : Cell m.val, walkHeat ℓ s m e.steps a * jumpMark ℓ B e.level (meshSite a)) ≤
      10 * exp (-(L * (e.level+1) + if e.level = 0 then 0 else pinPrice B τ)) := by
  let v := L * (e.level+1) + if e.level = 0 then 0 else pinPrice B τ
  let t : ℝ := e.steps * s
  obtain ⟨hp,hk⟩ := e.length_bounds h
  have ht' : 0 < t := by unfold t; positivity
  have hh (x) : jumpMark ℓ B e.level x ≤ stepGrowth ℓ t x * exp (-v) := by
    rw [stepGrowth,← exp_add,jumpMark]
    by_cases he : B * tripScale e.level < siteRadius ℓ x
    · rw [flag_yes he]
      apply one_le_exp
      rw [← sub_eq_add_neg,sub_nonneg]
      exact (step_decay e.level hτ hb hu (e.time_identity h ht)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (mul_nonneg (zero_le_one.trans hb) (tripScale_pos _).le) he.le _)
          (by positivity))
    · rw [flag_no he]; exact (exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha.step _ hp hk).growth (exp_pos _).le)
  rw [expect_mul]
  refine expect_le_expect fun a _ ↦ ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh _) (walkHeat_nn hl hs _ _ _)

end CoulombBEC
