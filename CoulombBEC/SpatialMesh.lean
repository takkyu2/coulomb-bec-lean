module

public import CoulombBEC.SiteRadius

/-!
# Equivariant measurable rounding on the rational subgroup of the unit circle
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

abbrev Cell (m : ℕ) := Fin 3 → ZMod m

variable (m : ℕ) [NeZero m]

def circleError (x : UnitAddCircle) : UnitAddCircle :=
  (((AddCircle.equivIoc 1 (-1/2) (m • x)).val / (m:ℝ) : ℝ) : UnitAddCircle)

omit [NeZero m] in
theorem circleError_meas : Measurable (circleError m) := by
  have ht : Continuous (fun x : UnitAddCircle ↦ m • x) := continuous_const_smul m
  have hu := measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIoc 1 (-1/2)).measurable.comp ht.measurable)
  exact (AddCircle.continuous_mk' (1:ℝ)).measurable.comp (hu.div_const _)

theorem circleError_bound (x : UnitAddCircle) : ‖circleError m x‖ ≤ 1/(2*m) := by
  let a := AddCircle.equivIoc 1 (-1/2) (m • x)
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have ha : |a.val/(m:ℝ)| ≤ 1/(2*m) := by
    rw [abs_div,abs_of_pos hm,div_le_div_iff₀ hm (by positivity)]
    obtain ⟨h₁,h₂⟩ := a.property
    have h : |a.val| ≤ 1/2 := by rw [abs_le];constructor <;> linarith
    nlinarith
  rw [circleError,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr ?_]
  · exact ha
  · rw [abs_one]
    exact ha.trans (one_div_le_one_div_of_le zero_lt_two (by linarith))

theorem round_exists (x : UnitAddCircle) :
    ∃ j : ZMod m, ZMod.toAddCircle j = x - circleError m x := by
  have hm : (m:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have he : m • (x - circleError m x) = 0 := by
    rw [smul_sub,circleError,← AddCircle.coe_nsmul,nsmul_eq_mul,
      mul_div_cancel₀ _ hm,AddCircle.coe_equivIoc,sub_self]
  obtain ⟨n,_,hn⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos m)).mp he
  exact ⟨n,by rw [ZMod.toAddCircle_natCast]; simpa only [mul_one] using hn⟩

def circleIndex (x : UnitAddCircle) := (round_exists m x).choose

theorem circleIndex_spec (x : UnitAddCircle) :
    ZMod.toAddCircle (circleIndex m x) = x - circleError m x :=
  (round_exists m x).choose_spec

theorem circleIndex_shift (x : UnitAddCircle) (j : ZMod m) :
    circleIndex m (x + ZMod.toAddCircle j) = circleIndex m x + j := by
  apply ZMod.toAddCircle_injective m
  have hj : m • ZMod.toAddCircle j = 0 := by
    rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  simp only [circleIndex_spec,map_add,circleError,smul_add,hj,add_zero]
  abel

theorem circleIndex_fiber (j : ZMod m) : MeasurableSet {x | circleIndex m x = j} := by
  simp_rw [← (ZMod.toAddCircle_injective m).eq_iff,circleIndex_spec]
  exact measurableSet_eq_fun (measurable_id.sub (circleError_meas m)) measurable_const

end CoulombBEC
