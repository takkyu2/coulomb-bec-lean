module

public import CoulombBEC.ScaledElectric
public import CoulombBEC.TailForceError
public import CoulombBEC.PeriodicDecay

/-!
# Scaling the physical cutoff and the wave number together
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

open Real

theorem core (hR : 0 < R) (ℓ : ℝ) (p : Wave) :
    1 - smoothFactor ℓ R p =
      energy ℓ p * R^2 * radTransform unitCore (R • point (mesh ℓ) p) / (4*π) := by
  let k := point (mesh ℓ) p
  have h := (cut_flat hR).point_charge k
  rw [cutProfile,stretch_transform hR] at h
  change 1 - radTransform (deriv (deriv _)) k / (4*π) =
    ‖k‖^2 * R^2 * radTransform unitCore (R • k) / (4*π)
  field_simp
  unfold cutProfile
  linarith only [h]

theorem smooth (hR : 0 < R) (hr : 0 < r) (ℓ : ℝ) (p : Wave) :
    smoothFactor ℓ (R/r) p = smoothFactor (r*ℓ) R p := by
  have he : (R/r) • point (mesh ℓ) p = R • point (mesh (r*ℓ)) p := by
    ext a
    simp only [point,PiLp.smul_apply,smul_eq_mul,mesh]
    ring
  suffices 1 - smoothFactor ℓ (R/r) p = 1 - smoothFactor (r*ℓ) R p by linarith
  rw [core (div_pos hR hr),core hR,he,energy_rescale _ hr]
  ring

theorem cutoff (hR : 0 < R) (hr : 0 < r) (ℓ L : ℝ) (q : Wave) :
    finiteFactor ℓ (R/r) L q = finiteFactor (r*ℓ) R (L/r) q := by
  simp only [finiteFactor,energy_rescale _ hr,div_pow,
    div_le_div_iff_of_pos_right (by positivity : 0 < r^2),smooth hR hr]

theorem project (hr : 0 < r) (ℓ : ℝ) (p q : Wave) :
    projectionK ℓ p q = projectionK (r*ℓ) p q := by
  have he : twiceDot (r*ℓ) p q = twiceDot ℓ p q / r^2 := by
    rw [twiceDot,twiceDot,mul_div_assoc,sum_div]
    congr 1
    refine sum_congr rfl fun _ _ ↦ ?_
    unfold mesh
    ring
  rw [projectionK,projectionK,he,energy_rescale _ hr,← mul_div_assoc,
    div_div_div_cancel_right₀ (by positivity)]

theorem projection (hR : 0 < R) (hr : 0 < r) (ℓ L : ℝ) (p : Wave) :
    finiteProj ℓ (R/r) L p = finiteProj (r*ℓ) R (L/r) p := by
  funext q
  rw [finiteProj,finiteProj,cutoff hR hr,project hr]

end Zoom

end CoulombBEC
