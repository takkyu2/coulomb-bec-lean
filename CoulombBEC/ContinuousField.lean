module

public import CoulombBEC.FineReading

/-!
# Simultaneous large increments of the actual smoothed potential
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J Q : Type} [Fintype J] [Fintype Q] {b : Box} {s : ℝ} {a : J → Site} {μ : J → ℝ}
    {e : Q → J → ℝ} {z : Q → Site} {u : Q → Torus b.N → ℝ}
    {x₀ x₁ : Q → Site}
variable {L c B : ℝ} {ψ : Amp b.N} {F : FieldFn b.N}

def fieldLevel (s L c : ℝ) := 2 + surveyLevel s (areaConstant L) c / dipoleUnit

theorem fieldLevel_pos (s L c : ℝ) : 0 < fieldLevel s L c :=
  add_pos zero_lt_two (div_pos (zero_lt_one.trans_le (surveyLevel_one ..)) dipoleUnit_pos)

theorem smoothPotential_cont (hl : 1 < b.side/2) (x : Site) :
    Continuous (fun X ↦ smoothPotential b X x) := by
  have h := siteConv_cont (cont_int (μ:=volume) (oneCloud_cont hl)) (cloudPDF_cont probeRadius_pos b.side)
  exact (continuous_finsetSum _ (fun i _ ↦
    h.comp ((continuous_site i).sub continuous_const))).div_const _

theorem smoothPotential_space (hl : 1 < b.side/2) (X : Torus b.N) :
    Continuous (smoothPotential b X) := by
  have h := siteConv_cont (cont_int (μ:=volume) (oneCloud_cont hl)) (cloudPDF_cont probeRadius_pos b.side)
  exact (continuous_finsetSum _ (fun i _ ↦
    h.comp (continuous_const.sub continuous_id))).div_const _

theorem Ground.potential_tail [Nonempty Q] (h : Ground b ψ) (hF : RealWave F ψ)
    (hs : 0 < s) (ht : s < 1) (hg : innerGain s)
    (hl : 40 < b.side/2) (hd : 1 ≤ b.density) (hz : ApartSites b.side z)
    (ha : AreaCount b.side L z) (hc : 0 < c)
    (h₀ : ∀ q, siteRadius b.side (x₀ q-z q) ≤ 1/8)
    (h₁ : ∀ q, siteRadius b.side (x₁ q-z q) ≤ 1/8)
    {D : Set (Torus b.N)} (hD : MeasurableSet D)
    (he : ∀ X ∈ D, ∀ q, c*b.density ≤ pocketCount b (z q) X ∧
      fieldLevel s L c ≤ |smoothPotential b X (x₁ q) - smoothPotential b X (x₀ q)|) :
    (∫ X in D, ‖F X‖^2) ≤
      Real.exp (-(2 * (surveyFraction c * b.density * Fintype.card Q))) := by
  obtain ⟨t,ν,m⟩ := fine_rule hs ht hl
  exact h.area_field_tail hF m.toSpatialRule hg hd (m.dipoles hz h₀ h₁) ha hc le_rfl hD
    (fun X hX q ↦ ⟨(he X hX q).1,m.read_large (he X hX q).2⟩)

end CoulombBEC
