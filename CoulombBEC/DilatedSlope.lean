module

public import CoulombBEC.DilatedFactor
public import CoulombBEC.OrientedPair

/-!
# Phase derivatives at the correct physical resolution
-/

@[expose] public section
noncomputable section
open Finset Filter Topology

namespace CoulombBEC

namespace Zoom

variable {b : Box} {ψ z : Amp b.N} {p q : Wave} {ℓ R r L A P T : ℝ}
    {u : Wave → ℝ} {t : Finset Wave} {S : Set (Amp b.N)}

theorem slope (hR : 0 < R) (hr : 0 < r) (ℓ L : ℝ) (p : Wave) (a : Fin 3) :
    finiteSlope ℓ (R/r) L p a =
      fun q ↦ r * finiteSlope (r*ℓ) R (L/r) p a q := by
  funext q
  simp only [finiteSlope,finitePair,projection hR hr,mesh]
  rw [show 2*Real.pi/(r*ℓ) = (2*Real.pi/ℓ)/r by ring]
  field_simp

theorem scale_decay {K : ℝ} (hc : FieldDecay ℓ A u t)
    (hv : K^2 * A ≤ T) :
    FieldDecay ℓ T (fun q ↦ K*u q) t := by
  intro q hq
  have hg : 0 ≤ green ℓ q := div_nonneg zero_le_one (energy_nonneg _ _)
  have he := mul_le_mul_of_nonneg_right hv hg
  rw [mul_pow]
  constructor
  · linear_combination K^2 * (hc q hq).1 + he
  linear_combination K^2 * (hc q hq).2 + he

theorem larger_decay (hc : FieldDecay ℓ A u t) (he : A ≤ T) : FieldDecay ℓ T u t := by
  simpa only [one_mul] using scale_decay hc (K:=1) (T:=T) (by simpa)

theorem project_cap (hℓ : 0 < ℓ) (hR : 0 < R) (hr : 0 < r)
    (p : Wave) (L : ℝ) (t : Finset Wave) :
    FieldDecay (r*ℓ) (energy ℓ p / r^2 * smoothSize R) (finiteProj ℓ (R/r) L p) t := by
  rw [projection hR hr,← energy_rescale _ hr]
  exact proj_decay (mul_pos hr hℓ) hR (L/r) p t

def ridge (R r t : ℝ) := pairCost R * t^2 / r^2

theorem ridge_pos (R : ℝ) (hr : 0 < r) (hu : 0 < A) : 0 < ridge R r A := by
  have := pairCost_pos R
  unfold ridge
  positivity

theorem slope_cap (hℓ : 0 < ℓ) (hR : 0 < R) (hr : 0 < r)
    (hp : p ≠ 0) (hu : energy ℓ p ≤ r^2)
    (hL : (radius (r*ℓ) p)⁻¹ ≤ (L/r)^2) (a : Fin 3) (ht : 0 ∉ t) :
    FieldDecay (r*ℓ) (ridge R r (energy ℓ p)) (finiteSlope ℓ (R/r) L p a) t := by
  have hm : energy (r*ℓ) p ≤ 1 := by
    rw [energy_rescale _ hr]
    exact (div_le_one (by positivity)).mpr hu
  have hl := mul_pos hr hℓ
  rw [slope hR hr]
  apply scale_decay (improved_slope hl hR (radius_pos hl hp) hL hm a t ht)
  rw [ridge,energy_rescale _ hr]
  exact le_of_eq (by field_simp)

end Zoom

end CoulombBEC
