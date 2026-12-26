module

public import CoulombBEC.LocalObservables
public import CoulombBEC.PositionStatistics
public import CoulombBEC.BallSquares
public import CoulombBEC.ShortIncidence

/-!
# Simultaneous local estimates for any canonical complex phase
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {u : State b.N} {ψ : Amp b.N} {F G : FieldFn b.N}

theorem represents.mean (hF : represents u F) (h : ComplexGround b u)
    (hg : Ground b ψ) (hG : RealWave G ψ) (H : Torus b.N → ℝ) :
    meanAt F H = expect G H := by
  rw [meanAt,boxHaar_eq,expect]
  refine integral_congr_ae ?_
  filter_upwards [hF.modulus h hg hG] with X hx
  rw [hx]

theorem hits_eq {N : ℕ} (ℓ : ℝ) (z : Site) (X : Torus N) :
    hits ℓ z X = ballCount ℓ z X := by
  simp only [hits,inBall,Nat.cast_ofNat,ballCount,smallBall,cellRadius,site,Pi.sub_def]
  rfl

theorem finiteWave_eq {N : ℕ} (t : Finset (Config N)) (c : Config N → ℝ) :
    finiteWave t c = trigSum t id c := by
  funext X
  simp only [finiteWave,trigSum,character_formula,id_eq,Pi.neg_apply]

theorem simultaneous_crowding :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ (s : Finset (CellIndex b.side)) (n : ℕ),
        (∫ X in {X | C * (b.density * (s.card+1 : ℝ) + n + 1) ≤
          ∑ j ∈ s, hits b.side (cellPoint j) X}, ‖F X‖^2 ∂boxHaar b.N) ≤ (1/2:ℝ)^(2*n+4) := by
  refine ⟨gridThreshold,gridThreshold_pos,fun b u F hl hd h hF s n ↦ ?_⟩
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨G,hG⟩ := hψ.1.real_wave
  rw [hF.event h hψ hG]
  simp only [hits_eq]
  exact hψ.grid_tail hl hd hG s n

theorem local_square_form :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ (s : Finset (CellIndex b.side)) (t : Finset (Config b.N)) (c : Config b.N → ℝ),
        meanAt F (fun X ↦ (∑ j ∈ s, hits b.side (cellPoint j) X ^ 2) * ‖finiteWave t c X‖^2) ≤
          C * b.density * (meanAt F (testEnergy b.side t c) +
            b.density * s.card * meanAt F (fun X ↦ ‖finiteWave t c X‖^2)) := by
  refine ⟨ballSquaresCost,ballSquaresCost_pos,fun b u F hl hd h hF s t c ↦ ?_⟩
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨G,hG⟩ := hψ.1.real_wave
  simp only [hF.mean h hψ hG,hits_eq,finiteWave_eq]
  exact hψ.ball_squares hl hd hG s (trig_observable _ t id c)

theorem uniform_annulus :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ δ R : ℝ, 0 < δ → δ < R → R < b.side/2 →
        Integrable (annulusLoad b δ R) ((boxHaar b.N).withDensity
          (fun X ↦ ENNReal.ofReal (‖F X‖^2))) ∧
        meanAt F (annulusLoad b δ R) ≤ b.N *
          (C * (4*π*(δ⁻¹-R⁻¹)) / b.density + D * (4*π*(R-δ))^2) := by
  refine ⟨marginalConstant 2,marginalConstant 3,marginalConstant_nn _,marginalConstant_nn _,
    fun b u F hl hd h hF δ R hδ hr hs ↦ ?_⟩
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨G,hG⟩ := hψ.1.real_wave
  have he : (boxHaar b.N).withDensity (fun X ↦ ENNReal.ofReal (‖F X‖^2)) = positionLaw G := by
    rw [boxHaar_eq,positionLaw]
    apply withDensity_congr_ae
    filter_upwards [hF.modulus h hψ hG] with X hx
    simp [hx]
  rw [he,hF.mean h hψ hG,← positionLaw_integral hG]
  exact hψ.coulomb_annulus hl hd hG hδ hr hs

end CoulombBEC
