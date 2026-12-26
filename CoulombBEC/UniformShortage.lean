module

public import CoulombBEC.RegionalEstimate

/-!
# A joint exponential tail and a variational bound for every choice of separated regions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

theorem uniform_shortage :
    ∃ R α C c : ℝ, 40 ≤ R ∧ 0 < α ∧ 0 < C ∧ 0 < c ∧
      ∀ (b : Box) (u : State b.N), R < b.side/2 → 1 ≤ b.density → ComplexGround b u →
      ∀ t : Finset (UnitAddTorus (Fin 3)), t.Nonempty → disjointRegions b.side R t →
        (∀ (v : State b.N) (A : UnitAddTorus (Axis b.N) → ℂ), represents v A →
          Domain b.side (realPart v) → Domain b.side (imagPart v) →
          α * b.density * (t.card:ℝ) * complexMass v ≤
            complexForm b.side v - complexForm b.side u * complexMass v +
              C * meanAt A (particleCount b.side R t)) ∧
        (∀ F, represents u F →
          (∫ X in {X | particleCount b.side R t X ≤ c * b.density * (t.card:ℝ)},
            ‖F X‖^2 ∂boxHaar b.N) ≤ Real.exp (-(2*c*b.density*(t.card:ℝ)))) := by
  obtain ⟨p⟩ := pricing_exists
  obtain ⟨R,hR⟩ := outer_scale p
  have hr : 0 < R := by linarith only [hR.size]
  refine ⟨R,sourceStrength R,p.T,deficitRate p R,hR.size,strength_pos hr,p.T_pos,
    deficitRate_pos p hr,?_⟩
  intro b u hl hd hu t hn ht
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨F,hF⟩ := hψ.1.real_wave
  constructor
  · intro v A ha hf hi
    rw [hu.energy_eq hψ]
    exact hψ.all_regions ha hf hi hR hd hl (spaced_eq.mp ht) hn
  intro G hg
  rw [hg.event hu hψ hF]
  exact hψ.region_probability hF hR hd hl (spaced_eq.mp ht) hn

end CoulombBEC
