module

public import CoulombBEC.TubeGeometry
public import CoulombBEC.TrackMoments

/-!
# A volume independent centering of the short tag on each grid
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E : ℝ}

namespace PathGrid

variable (j : PathGrid b τ)

def retained (x : j.Track) := flag (inTube b.side 1 j.dyadic x)
def shortMean := (𝔼 x, j.single x * j.retained x) / 𝔼 x, j.single x
def centeredTag (x : j.Track) := j.retained x - j.shortMean

theorem retained_eq (z : j.Point) (x : j.Tracks) (i : Fin b.N) :
    flag (j.short (bringHome z x) i) = j.retained (x i) :=
  congrArg flag (propext (j.short_iff x z i))

theorem single_mass (hτ : 0 < τ) : 0 < 𝔼 x, j.single x := by
  rw [expect_eq_sum_div_card]
  exact div_pos (sum_pos (fun x _ ↦ j.single_pos hτ x) univ_nonempty) (by simp)

theorem shortMean_mem (hτ : 0 < τ) : 0 ≤ j.shortMean ∧ j.shortMean ≤ 1 := by
  refine ⟨div_nonneg (Finset.expect_nonneg fun x _ ↦
      mul_nonneg (j.single_pos hτ x).le (flag_nn _)) (j.single_mass hτ).le, ?_⟩
  rw [shortMean,div_le_iff₀ (j.single_mass hτ),one_mul]
  exact expect_le_expect fun x _ ↦ mul_le_of_le_one_right (j.single_pos hτ x).le (flag_le _)

theorem shortMean_large (hτ : 0 < τ) (hu : τ ≤ tubeTime)
    (ha : Resolved b.side j.s j.m (j.n+1)) : 1/2 ≤ j.shortMean := by
  rw [shortMean,le_div_iff₀ (j.single_mass hτ),one_div,inv_mul_eq_div]
  exact tube_free b.side_pos (j.step_pos hτ) j.dyadic
    (by push_cast; exact j.duration) hτ le_rfl hu ha

theorem centered_bound (hτ : 0 < τ) (x : j.Track) : |j.centeredTag x| ≤ 1 := by
  have hp : 0 ≤ j.retained x := flag_nn _
  have hu : j.retained x ≤ 1 := flag_le _
  obtain ⟨ha,hb⟩ := j.shortMean_mem hτ
  rw [centeredTag,abs_le]
  constructor <;> linarith

theorem centered_zero (hτ : 0 < τ) : (𝔼 x, j.single x * j.centeredTag x) = 0 := by
  simp only [centeredTag,mul_sub,expect_sub_distrib,← expect_mul,shortMean]
  rw [mul_div_cancel₀ _ (j.single_mass hτ).ne',sub_self]

end PathGrid

end CoulombBEC
