module

public import CoulombBEC.Torus

/-!
# Translation and modulation in the position representation
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset

namespace CoulombBEC

open scoped ENNReal ComplexConjugate

variable {N : ℕ} {F G : FieldFn N}

theorem character_L2 (k : Config N) : MemLp (character k) 2 volume :=
  ContinuousMap.memLp volume ℂ _

theorem character_mul (hF : MemLp F 2 volume) (k : Config N) :
    MemLp (fun x ↦ character k x * F x) 2 volume :=
  hF.mono ((character k).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by simp [character_norm])

theorem fc_integrable (hF : MemLp F 2 volume) (k : Config N) :
    Integrable (fun x ↦ character (-k) x * F x) :=
  (character_mul hF _).integrable (by norm_num)

theorem fc_add (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (k : Config N) :
    fc (fun x ↦ F x + G x) k = fc F k + fc G k := by
  simp only [fc, mul_add]
  exact integral_add (fc_integrable hF k) (fc_integrable hG k)

theorem fc_sub (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) (k : Config N) :
    fc (fun x ↦ F x - G x) k = fc F k - fc G k := by
  simp only [fc, mul_sub]
  exact integral_sub (fc_integrable hF k) (fc_integrable hG k)

theorem fc_modulate (F : FieldFn N) (v k : Config N) :
    fc (fun x ↦ character (-v) x * F x) k = fc F (k+v) := by
  simp only [fc, neg_add, character_add, mul_assoc]

theorem translate_norm (hF : MemLp F 2 volume) (z : Torus N) :
    MemLp (fun x ↦ F (x + z)) 2 volume :=
  hF.comp_measurePreserving (measurePreserving_add_right volume z)

theorem fc_translate (F : FieldFn N) (z : Torus N) (k : Config N) :
    fc (fun x ↦ F (x + z)) k = character k z * fc F k := by
  rw [fc, fc, ← integral_add_right_eq_self (fun x ↦ character (-k) x * F x) z,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hh : character k z * character (-k) z = 1 := by
    rw [← character_add, add_neg_cancel, character_zero]
  dsimp only
  rw [character_translate]
  linear_combination -character (-k) x * F (x+z) * hh

theorem fc_difference (hF : MemLp F 2 volume) (z : Torus N) (k : Config N) :
    fc (fun x ↦ F (x+z) - F x) k = (character k z - 1) * fc F k := by
  rw [fc_sub (translate_norm hF z) hF, fc_translate, sub_mul, one_mul]

end CoulombBEC
