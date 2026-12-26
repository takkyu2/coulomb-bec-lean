module

public import CoulombBEC.PointObservables
public import CoulombBEC.PointGraph
public import CoulombBEC.VelocityRate
public import CoulombBEC.PositionStatistics

/-!
# The canonical complex equation and uniform velocity incidence
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

theorem represents_scale {N : ℕ} {F : FieldFn N} {f : Amp N}
    (hf : RealWave F f) (z : ℂ) :
    represents (fun k ↦ z*(f k:ℂ)) (fun X ↦ z * F X) := by
  refine ⟨hf.lp.const_mul z,fun k ↦ ?_⟩
  simpa only [boxHaar_eq,fc,character_formula,Pi.neg_apply,mul_left_comm _ z,integral_const_mul]
    using congrArg (fun t : ℂ ↦ z * t) (hf.formula k).symm

theorem canonical_point_equation (b : Box) :
    ∃ G H : UnitAddTorus (Fin 3) → ℝ, Continuous H ∧
      MemLp (fun z ↦ (G z:ℂ)) 2 (Measure.pi fun _ ↦ AddCircle.haarAddCircle) ∧
      (∀ q : Wave, (∫ z : UnitAddTorus (Fin 3),
        (∏ a, fourier (-q a) (z a)) * (G z:ℂ) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) =
        ((green b.side q / b.volume:ℝ):ℂ)) ∧
      (∀ z, imageRadius b.side z ≤ b.side/8 →
        G z = 1/(4*π*imageRadius b.side z) + H z) ∧
      ∀ u : State b.N, ComplexGround b u →
        ∃ F L, represents u F ∧ represents (fun k ↦ free b.side k * u k) L ∧
          ∀ᵐ X ∂boxHaar b.N, L X + pointPotential b G X * F X = complexForm b.side u * F X := by
  let R := b.side/4
  have hp := b.side_pos
  have hr : 0 < R := by unfold R; positivity
  have hs : R < b.side/2 := by unfold R; linarith
  have hu := green_kernel hr hs
  refine ⟨greenKernel b.side R,fun z ↦ longKernel b.side R z - ∫ y, siteCore b.side R y,
    ?_,hu.lp,?_,?_,?_⟩
  · exact (Complex.continuous_re.comp
      (siteSeries_cont ((longSymbol_sum hp hr).div_const (b.side^3)))).sub continuous_const
  · intro q
    simpa only [siteCoeff,wave_product,Pi.neg_apply] using! hu.symbol q
  · intro z hz
    change siteRadius b.side z ≤ b.side/8 at hz
    change _ = 1/(4*π*siteRadius b.side z) + _
    rw [greenKernel,centeredCore,siteCore,radQuot,cut_one hr (radius_nn hp z)
      (by unfold R; linarith)]
    ring
  intro u h
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨F,hF⟩ := hψ.1.real_wave
  obtain ⟨L,hL⟩ := hψ.eigen.regular.lap.represent
  obtain ⟨z,_,hz⟩ := h.phase hψ
  refine ⟨fun X ↦ z*F X,fun X ↦ z*L X,?_,?_,?_⟩
  · rw [show u = _ from funext hz]
    exact represents_scale hF z
  · have he : (fun k ↦ (free b.side k : ℂ) * u k) =
        fun k ↦ z * (lap b.side ψ k:ℂ) := by
      funext k
      rw [hz,lap,Complex.ofReal_mul]
      ring
    rw [he]
    exact represents_scale hL z
  rw [boxHaar_eq,h.energy_eq hψ]
  filter_upwards [hψ.eigen.point_equation hr hs hF hL] with X hx
  change z * L X + (pairPotential b (greenKernel b.side R) X:ℂ) * (z * F X) =
    (form b.side ψ:ℂ) * (z * F X)
  linear_combination z * hx

theorem uniform_velocity :
    ∃ C : ℝ → ℝ, (∀ R, 0 < C R) ∧
      ∀ (b : Box) (u : State b.N) (R P : ℝ), ComplexGround b u → 1 ≤ b.side →
        0 < R → R < b.side/2 → 1 ≤ P → P^7 ≤ b.density →
        ∃ D : Axis b.N → UnitAddTorus (Axis b.N) → ℂ,
          (∀ j, represents (fun k ↦ component b.side k j * u k) (D j)) ∧
          (∀ j, Integrable (velocityWeight b R D j) (boxHaar b.N)) ∧
          (∑ j, ∫ X, velocityWeight b R D j X ∂boxHaar b.N) ≤ b.N * C R / P^2 := by
  refine ⟨velocityCost,velocityCost_pos,fun b u R P h hl hr hs hp hd ↦ ?_⟩
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨D,hD⟩ := hψ.1.momentum_fields
  obtain ⟨z,hn,hz⟩ := h.phase hψ
  let M := fun j X ↦ z * D j X
  refine ⟨M,?_,?_⟩
  · intro j
    have he : (fun k ↦ (component b.side k j:ℂ) * u k) =
        fun k ↦ z * (momentum b.side j ψ k:ℂ) := by
      funext k
      rw [hz,momentum,Complex.ofReal_mul]
      ring
    rw [he]
    exact represents_scale (hD j) z
  have he (j : Axis b.N) :
      velocityWeight b R M j =
        fun X ↦ (incident (ballKernel b.side R 1) j.1 X / b.density)^2 * ‖D j X‖^2 := by
    funext X
    simp only [M,velocityWeight,norm_mul,hn,one_mul,shortLoad,incident,ballKernel,
      ballPower,pow_one]
    rfl
  simp only [boxHaar_eq,he]
  exact hψ.velocity_incident hl hp hd hr hs hD

end CoulombBEC
