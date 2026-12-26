module

public import CoulombBEC.TailPartition

/-!
# Physical mass of the inverse seven-halves weight on a periodic box
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {ℓ R : ℝ}

def volumeShell := 64 + 32 * π * smearMass
def volumeHalf := 2 * volumeShell * 4^3

theorem volumeShell_pos : 0 < volumeShell := by
  have := smearMass_pos
  unfold volumeShell
  positivity

theorem volumeHalf_pos : 0 < volumeHalf :=
  mul_pos (mul_pos zero_lt_two volumeShell_pos) (by norm_num)

theorem reached_int (ℓ R : ℝ) : Integrable (reached ℓ R) volume := by
  have hh : MeasurableSet {x | siteRadius ℓ x ≤ R} :=
    measurableSet_le (siteRadius_cont ℓ).measurable measurable_const
  have he : reached ℓ R = Set.indicator {x | siteRadius ℓ x ≤ R} (fun _ ↦ (1:ℝ)) := by
    funext x
    by_cases hx : siteRadius ℓ x ≤ R <;> simp [reached,Set.indicator,hx]
  rw [he]
  exact (integrable_const _).indicator hh

theorem reached_volume (hl : 0 < ℓ) (hr : 0 < R) :
    physicalMass ℓ (reached ℓ R) ≤ volumeShell * R^3 := by
  have hd := smearMass_pos
  rcases lt_or_ge (2*R) (ℓ/2) with hs|hs
  · have hh (x : Site) : cloudHeight (2*R) * reached ℓ R x ≤ smearKernel ℓ (2*R) x := by
      by_cases hx : siteRadius ℓ x ≤ R
      · rw [reached,ite_eq_left hx,mul_one,smearKernel,
          smearRad_near (by positivity) (radius_nn hl _) (by linarith)]
      rw [reached,ite_eq_right hx,mul_zero]
      exact (smear_bounds (by positivity) ℓ _).1
    have hh' := integral_mono ((reached_int ℓ R).const_mul (cloudHeight (2*R)))
      (cont_int (smear_cont (by positivity) ℓ)) hh
    rw [integral_const_mul,smear_total hl (by positivity) hs,cloudHeight,inv_mul_eq_div,
      div_le_div_iff₀ (by positivity) (by positivity)] at hh'
    unfold physicalMass volumeShell
    linarith only [hh',pow_pos hr 3]
  have hh := integral_mono (reached_int ℓ R) (integrable_const 1) (reached_le_one ℓ R)
  rw [integral_const,probReal_univ,one_smul] at hh
  exact (mul_le_of_le_one_right (pow_pos hl _).le hh).trans
    ((pow_le_pow_left₀ hl.le (show ℓ ≤ 4*R by linarith only [hs]) 3).trans
      (by unfold volumeShell; linarith only [show 0 ≤ π*smearMass*R^3 by positivity]))

theorem halfTail_volume (hl : 0 < ℓ) :
    physicalMass ℓ (fun x ↦ halfTail 3 (siteRadius ℓ x)) ≤ volumeHalf := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (1+ℓ) (by norm_num : (1:ℝ)<4)
  have hi (n : ℕ) (_ : n ∈ range L) :=
    (reached_int ℓ (4^(n+1))).const_mul (blockPrice 3 n)
  have ht := integral_mono (cont_int (halfTail_cont 3 hl))
    (integrable_finsetSum _ hi) (halfTail_block hl hL 3)
  rw [integral_finsetSum _ hi] at ht
  simp only [integral_const_mul] at ht
  refine (mul_le_mul_of_nonneg_left ht (pow_pos hl 3).le).trans ?_
  have hu := halfTail_mass (m:=3) (G:=fun n ↦ physicalMass ℓ (reached ℓ (4^(n+1))))
    volumeShell_pos.le (fun n ↦ reached_volume hl (by positivity)) L
  rw [mul_sum]
  exact le_trans (le_of_eq (sum_congr rfl (fun _ _ ↦ mul_left_comm ..))) hu

end CoulombBEC
