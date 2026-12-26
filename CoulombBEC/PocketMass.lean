module

public import CoulombBEC.RayCap

/-!
# Smooth local particle counts with a reservoir of size d
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {X : Torus b.N}

def pocketCount (b : Box) (z : Site) (X : Torus b.N) :=
  ∑ i, sampleBump b.side (1/8) i z X ^ 2

def pocketVec (b : Box) (z : Site) : Option (Fin b.N) → Torus b.N → ℝ
  | none => fun _ ↦ Real.sqrt b.density
  | some i => sampleBump b.side (1/8) i z

def pocketMark (b : Box) (z : Site) (i : Fin b.N) (X : Torus b.N) :=
  (Real.sqrt b.density / 2) * rayCoord (pocketVec b z) (some i) X

def pocketMass (b : Box) (z : Site) (X : Torus b.N) :=
  b.density * pocketCount b z X / (b.density + pocketCount b z X)

theorem pocketCount_nn (z : Site) (X : Torus b.N) : 0 ≤ pocketCount b z X :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem pocketVec_norm (z : Site) (X : Torus b.N) :
    ∑ j, pocketVec b z j X^2 = b.density + pocketCount b z X := by
  rw [Fintype.sum_option,pocketVec,Real.sq_sqrt b.density_pos.le]
  rfl

theorem pocketMark_sq (z : Site) (i : Fin b.N) (X : Torus b.N) :
    pocketMark b z i X ^ 2 = b.density * sampleBump b.side (1/8) i z X^2 /
      (b.density + pocketCount b z X) / 4 := by
  rw [pocketMark,mul_pow,div_pow,Real.sq_sqrt b.density_pos.le,rayCoord_sq,pocketVec_norm,
    pocketVec]
  ring

theorem pocketMark_half (z : Site) (i : Fin b.N) (X : Torus b.N) :
    pocketMark b z i X ^ 2 ≤ 1/2 := by
  have hd := b.density_pos
  have hn := pocketCount_nn z X
  have hu : sampleBump b.side (1/8) i z X^2 ≤ 1 :=
    pow_le_one₀ unitCore.nonneg unitCore.le_one
  rw [pocketMark_sq,div_le_iff₀ (by norm_num : (0:ℝ)<4),div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hu hd.le,hd,hn]

theorem pocketMark_sum (z : Site) (X : Torus b.N) :
    ∑ i, pocketMark b z i X^2 = pocketMass b z X / 4 := by
  simp only [pocketMark_sq,← sum_div,← mul_sum]
  rfl

theorem pocketMass_nn (z : Site) (X : Torus b.N) : 0 ≤ pocketMass b z X := by
  have := b.density_pos
  have := pocketCount_nn z X
  unfold pocketMass
  positivity

theorem pocketMass_le (z : Site) (X : Torus b.N) : pocketMass b z X ≤ b.density := by
  have hd := b.density_pos
  have hn := pocketCount_nn z X
  rw [pocketMass,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg b.density]

theorem pocketVec_smooth (hl : 1 < b.side/2) (z : Site)
    (j : Option (Fin b.N)) : BoxSmooth b.side (pocketVec b z j) := by
  cases j
  · exact BoxSmooth.const _ _
  exact sampleBump_smooth b.side_pos (by norm_num) (by linarith) _ _

theorem pocketVec_low (hd : 1 ≤ b.density) (z : Site) (X : Torus b.N) :
    1/2 ≤ ∑ j, pocketVec b z j X^2 := by
  rw [pocketVec_norm]
  linarith only [hd,pocketCount_nn z X]

theorem pocketMark_smooth (hl : 1 < b.side/2) (hd : 1 ≤ b.density)
    (z : Site) (i : Fin b.N) : BoxSmooth b.side (pocketMark b z i) :=
  (rayCoord_smooth (pocketVec_smooth hl z) (pocketVec_low hd z) (some i)).scale _

theorem pocketMark_cost (hl : 1 < b.side/2) (hd : 1 ≤ b.density)
    (z : Site) (X : Torus b.N) :
    ∑ i, realDir b.side (pocketMark b z i) X ≤
      ∑ i, realDir b.side (sampleBump b.side (1/8) i z) X := by
  have hz := pocketVec_smooth hl z
  have hp := pocketVec_low hd z
  have ht := rayCoord_scaled hz hp b.side_pos X
  have h₁ : 0 ≤ ∑ j, realDir b.side (rayCoord (pocketVec b z) j) X :=
    sum_nonneg fun _ _ ↦ realDir_nn ..
  have he := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pocketCount_nn z X))
    h₁).trans ((pocketVec_norm z X) ▸ ht :
      (∑ j, realDir b.side (rayCoord (pocketVec b z) j) X) * (b.density + pocketCount b z X) ≤ _)
  have h₀ : realDir b.side (pocketVec b z none) X = 0 := by
    simp [pocketVec,realDir,axisD_const]
  rw [Fintype.sum_option,Fintype.sum_option,h₀,zero_add] at he
  have hD (i : Fin b.N) : realDir b.side (pocketMark b z i) X =
      (Real.sqrt b.density / 2)^2 * realDir b.side (rayCoord (pocketVec b z) (some i)) X :=
    realDir_scale_sq (rayCoord_smooth hz hp (some i)) b.side_pos X _
  simp only [hD,← mul_sum,
    div_pow,Real.sq_sqrt b.density_pos.le]
  change _ ≤ ∑ i, realDir b.side (pocketVec b z (some i)) X
  linarith only [he,mul_nonneg (realDir_nn b.side (rayCoord (pocketVec b z) none) X)
    b.density_pos.le]

end CoulombBEC
