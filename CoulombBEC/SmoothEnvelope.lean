module

public import CoulombBEC.CoreDecay
public import CoulombBEC.ElectricTail

/-!
# A radial long-range multiplier on nested finite transfer sets
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {ℓ R L : ℝ} {p q : Wave}

def smoothFactor (ℓ R : ℝ) (q : Wave) := coreTail R (point (mesh ℓ) q)

def finiteFactor (ℓ R L : ℝ) (q : Wave) :=
  if energy ℓ q ≤ L^2 then smoothFactor ℓ R q else 0

def smoothSize (R : ℝ) := (2:ℝ)^6 * (tailCost R 0 + tailCost R 3)^2

def finiteProj (ℓ R L : ℝ) (p q : Wave) := projectionK ℓ p q * finiteFactor ℓ R L q

def finitePair (ℓ R L : ℝ) (p q : Wave) := finiteProj ℓ R L p q + finiteProj ℓ R L p (p-q)

def finiteSlope (ℓ R L : ℝ) (p : Wave) (a : Fin 3) (q : Wave) :=
  finitePair ℓ R L p q * (((q-p) a:ℝ) * mesh ℓ)

theorem point_neg (ℓ : ℝ) (p : Wave) : point (mesh ℓ) (-p) = -point (mesh ℓ) p := by
  ext a
  simp [point]

@[simp] theorem smoothFactor_neg (ℓ R : ℝ) (p : Wave) :
    smoothFactor ℓ R (-p) = smoothFactor ℓ R p := by rw [smoothFactor,point_neg,coreTail_even];rfl

@[simp] theorem finiteProj_neg (ℓ R L : ℝ) (p q : Wave) :
    finiteProj ℓ R L p (-q) = -finiteProj ℓ R L p q := by
  simp [finiteProj,projectionK,finiteFactor]
  split <;> ring

@[simp] theorem finiteProj_zero (ℓ R L : ℝ) (p : Wave) : finiteProj ℓ R L p 0 = 0 := by
  simp [finiteProj,projectionK]

@[simp] theorem finitePair_flip (ℓ R L : ℝ) (p q : Wave) :
    finitePair ℓ R L p (p-q) = finitePair ℓ R L p q := by
  simp [finitePair,add_comm]

theorem finiteProj_self (hl : 0 < ℓ) (R L : ℝ) (hp : p ≠ 0) :
    finiteProj ℓ R L p p = finiteFactor ℓ R L p := by
  have := energy_pos hl hp
  rw [finiteProj,projectionK,twiceDot_self,div_self (by positivity),one_mul]

theorem smoothSize_pos (R : ℝ) : 0 < smoothSize R := by
  have h0 := tailCost_pos R 0
  have h3 := tailCost_pos R 3
  unfold smoothSize
  positivity

theorem smoothFactor_le (hR : 0 < R) (ℓ : ℝ) (q : Wave) :
    |smoothFactor ℓ R q| ≤ tailCost R 0 := by
  simpa only [smoothFactor,Nat.mul_zero,pow_zero,one_mul] using coreTail_bound hR 0 (point (mesh ℓ) q)

theorem finiteFactor_le (hR : 0 < R) (ℓ L : ℝ) (q : Wave) :
    (1+energy ℓ q)^6 * finiteFactor ℓ R L q ^ 2 ≤ smoothSize R := by
  have ht := energy_nonneg ℓ q
  have h0 := tailCost_pos R 0
  have h3 := tailCost_pos R 3
  unfold finiteFactor
  split
  · unfold smoothSize
    rcases le_total (energy ℓ q) 1 with h|h
    · exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 6)
        (sq_le_sq.mpr ((smoothFactor_le hR ℓ q).trans (by rw [abs_of_pos (by positivity)]; linarith)))
        (sq_nonneg _) (by positivity)
    have he : energy ℓ q ^ 3 * |smoothFactor ℓ R q| ≤ tailCost R 3 := by
      rw [energy,← pow_mul]
      exact coreTail_bound hR 3 _
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ 1+energy ℓ q)
      (by linarith : 1+energy ℓ q ≤ 2*energy ℓ q) 6) (sq_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc,show energy ℓ q ^ 6 * smoothFactor ℓ R q ^ 2 =
      (energy ℓ q ^ 3 * |smoothFactor ℓ R q|)^2 by rw [mul_pow,sq_abs];ring]
    gcongr
    linarith only [he,h0]
  · simpa using (smoothSize_pos R).le

end CoulombBEC
