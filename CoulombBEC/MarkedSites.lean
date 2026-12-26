module

public import CoulombBEC.AreaSubset
public import CoulombBEC.DenseSites

/-!
# Exponential bound on marked increments at shifted sites
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {L c : ℝ} {z : Q → Site}
    {ψ : Amp b.N} {F : FieldFn b.N}

def LargeProbe (p : Pricing) (b : Box) (L c : ℝ) (z : Site) (v : Space) (X : Torus b.N) :=
  c*b.density ≤ pocketCount b z X ∧ fieldLevel p.s L c ≤ |fieldIncrement b z v X|

theorem radius_probe (hl : 1 < b.side/2) (z : Site) {v : Space} (hv : ‖v‖ ≤ 1/8) :
    siteRadius b.side (z - shiftBy b.side v - z) ≤ 1/8 := by
  rw [sub_right_comm,sub_self,zero_sub,siteRadius_neg,radius_shiftBy b.side_pos (by linarith)]
  exact hv

theorem Ground.marked_sites [Nonempty Q] (h : Ground b ψ) (hF : RealWave F ψ)
    (p : Pricing) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hz : ApartSites b.side z) (ha : AreaCount b.side L z) (hc : 0 < c)
    {v : Space} (hv : ‖v‖ ≤ 1/8) :
    (positionLaw F).real {X | ∀ q, LargeProbe p b L c (z q) v X} ≤
      Real.exp (-(2*surveyFraction c*b.density*Fintype.card Q)) := by
  have hl' : 1 < b.side/2 := by linarith
  have he : MeasurableSet {X | ∀ q, LargeProbe p b L c (z q) v X} := by
    simp only [Set.ofPred_forall,LargeProbe,Set.ofPred_and]
    refine MeasurableSet.iInter fun q ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_le measurable_const ((pocketCount_smooth hl' _).cont b.side_pos).measurable
    exact measurableSet_le measurable_const (fieldIncrement_cont hl' _ _).abs.measurable
  rw [hF.prob_event he,mul_assoc (2:ℝ) (surveyFraction c),mul_assoc (2:ℝ)]
  exact h.potential_tail hF p.short p.small p.gain hl hd hz ha hc
    (x₀:=z) (x₁:=fun q ↦ z q - shiftBy b.side v)
    (fun _ ↦ by rw [sub_self,siteRadius_zero];norm_num)
    (fun q ↦ radius_probe hl' _ hv) he (fun _ hX q ↦ hX q)

omit [Fintype Q] in
theorem subtype_event {Ω : Type} (s : Finset Q) (B : Q → Ω → Prop) :
    {X | ∀ q ∈ s, B q X} = {X | ∀ q : s, B q X} := by
  ext X
  simp

end CoulombBEC
