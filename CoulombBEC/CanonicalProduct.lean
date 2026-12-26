module

public import CoulombBEC.PointIteration
public import CoulombBEC.HeatMoment

/-!
# Ground-state product formula with the spatial transition density and genuine point charges
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

theorem canonical_product (b : Box) (hl : 1 < b.side/2) :
    let μ := Measure.pi fun _ : Fin 3 ↦ AddCircle.haarAddCircle
    ∃ (G : UnitAddTorus (Fin 3) → ℝ) (K : ℝ → UnitAddTorus (Fin 3) → ℝ),
      MemLp (fun z ↦ (G z:ℂ)) 2 μ ∧
      (∀ q : Wave, (∫ z, (∏ a, fourier (-q a) (z a)) * (G z:ℂ) ∂μ) =
        ((green b.side q / b.volume:ℝ):ℂ)) ∧
      (∀ s, 0 < s → Continuous (K s) ∧ (∀ z, 0 < K s z) ∧ (∫ z, K s z ∂μ) = 1 ∧
        (∀ q : Wave, (∫ z, (∏ a, fourier (-q a) (z a)) * (K s z:ℂ) ∂μ) =
          (Real.exp (-s * energy b.side q):ℂ)) ∧
        (∫ z, K s z * Real.exp ((8*s)⁻¹ * imageRadius b.side z^2) ∂μ) ≤ 4) ∧
      ∀ (u : State b.N) F, ComplexGround b u → represents u F → ∀ T ε : ℝ,
        0 < T → 0 < ε → ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n : ℕ, n*s ≤ T →
        let P := fun (A : UnitAddTorus (Axis b.N) → ℂ) (X : UnitAddTorus (Axis b.N)) ↦
          (Real.exp (s*(complexForm b.side u - pointPotential b G X)):ℂ) *
            ∫ Y, A Y * ((∏ i : Fin b.N, K s (fun j ↦ X (i,j) - Y (i,j)) : ℝ):ℂ) ∂boxHaar b.N
        MemLp (P^[n] F) 2 (boxHaar b.N) ∧
        Real.sqrt (∫ X, ‖P^[n] F X - F X‖^2 ∂boxHaar b.N) ≤ ε := by
  have hg := green_kernel (b:=b) zero_lt_one hl
  refine ⟨greenKernel b.side 1,siteHeat b.side,hg.lp,?_,?_,?_⟩
  · intro q
    simpa only [siteCoeff,wave_product,Pi.neg_apply] using! hg.symbol q
  · intro s hs
    refine ⟨siteHeat_cont b.side_pos hs,siteHeat_pos b.side_pos hs,
      siteHeat_mass b.side_pos hs,?_,heat_growth_bound b.side_pos hs⟩
    intro q
    simpa only [siteCoeff,wave_product,Pi.neg_apply,heat] using! siteHeat_coeff b.side_pos hs q
  intro u F hu hf T ε ht he
  filter_upwards [hu.iter_limit hf hl ht he,self_mem_nhdsWithin] with s hb hs n hn
  exact ⟨(jointStep_chain hl hs (complexForm b.side u) (represents_iff.mp hf).1 n).right
    hl (le_of_lt hs),hb n hn⟩

end CoulombBEC
