module

public import CoulombBEC.CountEvents

/-!
# Shortage probability and the full form-domain inequality for sharp ball counts
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {t : Finset Site} {R : ℝ} {p : Pricing} {u v : State b.N}
    {A F : FieldFn b.N} {ψ : Amp b.N}

def deficitRate (p : Pricing) (R : ℝ) := sourceStrength R / (2 * (p.T + 8*bumpExpense R))

theorem deficitRate_pos (p : Pricing) (hr : 0 < R) : 0 < deficitRate p R :=
  div_pos (strength_pos hr) (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg p.T_pos
    (mul_nonneg (by norm_num) (bumpExpense_nn _))))

theorem Ground.all_regions (h : Ground b ψ) (ha : represents v A)
    (hf : Domain b.side (realPart v)) (hi : Domain b.side (imagPart v))
    (hp : OuterScale p R) (hd : 1 ≤ b.density) (hl : R < b.side/2)
    (ht : Spaced b.side R t) (hn : t.Nonempty) :
    sourceStrength R * b.density * (t.card:ℝ) * complexMass v ≤
      complexForm b.side v - form b.side ψ * complexMass v +
      p.T * meanAt A (particleCount b.side R t) := by
  have hr : 0 < R := by linarith only [hp.size]
  have hu := green_kernel zero_lt_one (b:=b) (by linarith only [hp.size,hl])
  have hs := (h.bottom.regional hp hd hl ht hn).domain_complex hu (regional_cont p hr hl t)
    hf hi ha
  have hx := (represents_iff.mp ha).1
  have hc := (region_smooth hr hl t).cont b.side_pos
  have he : expect A (regionCount b R t) ≤ meanAt A (particleCount b.side R t) := by
    rw [meanAt,boxHaar_eq]
    refine integral_mono (expect_int hx hc) (particle_int ht hx) fun X ↦
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [particle_eq]
    exact region_upper hr t X
  unfold regionalGain at hs
  have hc' : Continuous (fun X ↦ p.T * regionCount b R t X) := continuous_const.mul hc
  rw [expect_sub hx continuous_const hc',expect_const,
    ha.mass_full hf hi,expect_scale] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left he p.T_pos.le]

theorem Ground.region_probability (h : Ground b ψ) (hF : RealWave F ψ)
    (hp : OuterScale p R) (hd : 1 ≤ b.density) (hl : R < b.side/2)
    (ht : Spaced b.side R t) (hn : t.Nonempty) :
    (∫ X in {X | particleCount b.side R t X ≤ deficitRate p R * b.density * (t.card:ℝ)},
      ‖F X‖^2) ≤ Real.exp (-(2 * deficitRate p R * b.density * (t.card:ℝ))) := by
  have hr : 0 < R := by linarith only [hp.size]
  have hu := green_kernel zero_lt_one (b:=b) (by linarith only [hp.size,hl])
  have he : 0 < p.T + 8*bumpExpense R :=
    add_pos_of_pos_of_nonneg p.T_pos (mul_nonneg (by norm_num) (bumpExpense_nn _))
  refine h.shortage_test hF hu (region_smooth hr hl t) (region_cost ht hr hl) he
    (A:=sourceStrength R * b.density * (t.card:ℝ)) ?_
    (h.bottom.regional hp hd hl ht hn)
    (measurableSet_le (particle_meas b R t) measurable_const) ?_
  · apply le_of_eq
    unfold deficitRate
    field_simp
  intro X hx
  change particleCount b.side R t X ≤ _ at hx
  rw [particle_eq] at hx
  linarith only [hx,region_upper hr t X]

end CoulombBEC
