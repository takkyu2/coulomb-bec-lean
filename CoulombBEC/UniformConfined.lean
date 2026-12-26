module

public import CoulombBEC.ConfinedArrivals

/-!
# Box-independent bound on the simultaneous shortage of short trajectories
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

theorem uniform_confined (L : ℝ) (hL : 1 ≤ L) :
    ∃ R a c T d : ℝ, 40 ≤ R ∧ 0 < a ∧ 0 < c ∧ 0 < T ∧ 1 ≤ d ∧ ∀ b : Box,
      3*R < b.side/2 → d ≤ b.density →
      let μ := Measure.pi fun _ : Fin 3 ↦ AddCircle.haarAddCircle
      ∃ (G : UnitAddTorus (Fin 3) → ℝ) (K : ℝ → UnitAddTorus (Fin 3) → ℝ),
        MemLp (fun z ↦ (G z:ℂ)) 2 μ ∧
        (∀ q : Wave, (∫ z, (∏ j, fourier (-q j) (z j)) * (G z:ℂ) ∂μ) =
          ((green b.side q / b.volume:ℝ):ℂ)) ∧
        (∀ s, 0 < s → Continuous (K s) ∧ (∀ z, 0 < K s z) ∧ (∫ z, K s z ∂μ) = 1 ∧
          ∀ q : Wave, (∫ z, (∏ j, fourier (-q j) (z j)) * (K s z:ℂ) ∂μ) =
            (Real.exp (-s * energy b.side q):ℂ)) ∧
        ∀ (u : State b.N) F, ComplexGround b u → represents u F → ∀ τ : ℝ, 0 < τ → τ ≤ T →
        let ν := fun D : ℕ ↦ Measure.pi fun _ : Fin (2^D-1+2) ↦ boxHaar b.N
        let W := fun D : ℕ ↦ trajectoryWeight b G K (complexForm b.side u)
          (τ/2^D) F (n:=2^D-1)
        (∀ D, Integrable (W D) (ν D)) ∧
        Tendsto (fun D ↦ ∫ X, W D X ∂ν D) atTop (𝓝 1) ∧
        ∀ t : Finset (UnitAddTorus (Fin 3)), t.Nonempty → disjointRegions b.side R t →
        (∀ x r, 1 ≤ r → (∑ z ∈ t, if imageRadius b.side (siteDelta x z) ≤ r
          then (1:ℝ) else 0) ≤ L*r^2) →
        ∀ᶠ D : ℕ in atTop, ∀ S, MeasurableSet S →
          (∀ X ∈ S, ∀ z ∈ t, confinedCount b R z (n:=2^D-1) X ≤ a*b.density) →
          (∫ X in S, W D X ∂ν D) ≤ Real.exp (-(c*b.density*t.card)) := by
  obtain ⟨g,he,hg⟩ := gate_exists L (by norm_num : (0:ℝ) < 1/2)
  subst L
  refine ⟨g.radius+1,g.count/2,g.rate,g.horizon,g.density,by linarith only [g.radius_floor],
    half_pos g.count_pos,g.rate_pos,g.horizon_pos,g.density_floor,fun b hl hd ↦ ?_⟩
  have hl' : 1 < b.side/2 := by linarith only [hl,g.radius_floor]
  have hk := green_kernel (b:=b) zero_lt_one hl'
  refine ⟨greenKernel b.side 1,siteHeat b.side,hk.lp,?_,?_,?_⟩
  · intro q
    simpa only [siteCoeff,wave_product,Pi.neg_apply] using! hk.symbol q
  · intro s hs
    refine ⟨siteHeat_cont b.side_pos hs,siteHeat_pos b.side_pos hs,
      siteHeat_mass b.side_pos hs,fun q ↦ ?_⟩
    simpa only [siteCoeff,wave_product,Pi.neg_apply,heat] using! siteHeat_coeff b.side_pos hs q
  intro u F hu hF τ hτ ht
  obtain ⟨f,A,h,_,hf,ha,_⟩ := oriented_ground b
  have ht' : τ ≤ 1 := ht.trans (min_le_left ..)
  have hh (D : ℕ) := trajectory_ground (n:=clockInterior D) hu hF h hf (clockStep τ D)
  refine ⟨fun D ↦ ?_,?_,fun t hn hs hw ↦ ?_⟩
  · have hp : 0 < clockStep τ D := by unfold clockStep; positivity
    exact (pointDensity_int (n:=clockInterior D) hl' (form b.side f) hp hf.lp).congr (hh D).symm
  · exact (h.path_mass hf ha hl' hτ ht').congr
      (fun D ↦ integral_congr_ae (hh D).symm)
  filter_upwards [g.confined hg h hf ha hl hd hτ ht hL hn hs hw] with D hD S hS hX
  exact (integral_congr_ae (ae_restrict_of_ae (hh D))).trans_le (hD S hS hX)

end CoulombBEC
