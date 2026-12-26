module

public import CoulombBEC.PhysicalEvents
public import CoulombBEC.Crowding
public import CoulombBEC.Phase
public import CoulombBEC.IncidentSquare

/-!
# Transferring local statistics to every canonical complex ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {u : State b.N} {ψ : Amp b.N} {F G : FieldFn b.N}

theorem boxHaar_eq (N : ℕ) : boxHaar N = volume := rfl

theorem represents_iff : represents u F ↔ MemLp F 2 volume ∧ fc F = u := by
  simp only [represents, Nat.cast_ofNat, boxHaar_eq,funext_iff,fc,character_formula,Pi.neg_apply,eq_comm]

theorem ComplexGround.represented (h : ComplexGround b u) :
    ∃ F, represents u F := by
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨F,hF⟩ := hψ.1.real_wave
  obtain ⟨z,_,hz⟩ := h.phase hψ
  refine ⟨fun X ↦ z * F X,represents_iff.mpr ⟨hF.lp.const_mul _,?_⟩⟩
  funext k
  rw [hz,← hF.formula]
  simp only [fc,mul_left_comm _ z,integral_const_mul]

theorem represents.modulus (h : ComplexGround b u) (hF : represents u F)
    (hg : Ground b ψ) (hG : RealWave G ψ) :
    ∀ᵐ X ∂volume, ‖F X‖ = ‖G X‖ := by
  obtain ⟨z,hn,hz⟩ := h.phase hg
  obtain ⟨hf,hf'⟩ := represents_iff.mp hF
  have he : fc F = fc (fun X ↦ z * G X) := by
    funext k
    rw [hf',hz,← hG.formula]
    simp only [fc,mul_left_comm _ z,integral_const_mul]
  filter_upwards [fc_unique hf (hG.lp.const_mul _) he] with X hx
  rw [hx,norm_mul,hn,one_mul]

theorem represents.event (hF : represents u F) (h : ComplexGround b u)
    (hg : Ground b ψ) (hG : RealWave G ψ) (A : Set (Torus b.N)) :
    (∫ X in A, ‖F X‖^2 ∂boxHaar b.N) = ∫ X in A, ‖G X‖^2 := by
  rw [boxHaar_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (hF.modulus h hg hG)] with X hx
  rw [hx]

theorem canonical_position {b : Box} {u : State b.N} (h : ComplexGround b u) :
    (∃ F, represents u F) ∧ ∀ F, represents u F → (∫ X, ‖F X‖^2 ∂boxHaar b.N) = 1 := by
  refine ⟨h.represented,fun F hF ↦ ?_⟩
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨G,hG⟩ := hψ.1.real_wave
  simpa only [Measure.restrict_univ] using (hF.event h hψ hG Set.univ).trans
    (by rw [Measure.restrict_univ]; exact hG.mass_eq.trans hψ.2.2.1)

theorem uniform_marginal :
    ∃ C : ℕ → ℝ, ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ I : Finset (Fin b.N), ∀ A, MeasurableSet A → restrictedTo I A →
        (∫ X in A, ‖F X‖^2 ∂boxHaar b.N) ≤ C I.card * (boxHaar b.N).real A := by
  refine ⟨marginalConstant,fun b u F hl hd h hF I A ha hr ↦ ?_⟩
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨G,hG⟩ := hψ.1.real_wave
  rw [hF.event h hψ hG,boxHaar_eq]
  refine DensityCap.event (hψ.joint_marginal hl hd I) (marginalConstant_nn _) hG ha ?_
  intro i hi X z
  refine hr _ _ fun j hj a ↦ ?_
  simp [place,ne_of_mem_of_not_mem hj hi]

theorem uniform_crowding :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Box) (u : State b.N) (F : UnitAddTorus (Axis b.N) → ℂ),
      1 ≤ b.side → 1 ≤ b.density → ComplexGround b u → represents u F →
      ∀ (n : ℕ) (z : UnitAddTorus (Fin 3)),
        (∫ X in {X | C * (b.density+n+1) ≤ hits b.side z X}, ‖F X‖^2 ∂boxHaar b.N) ≤
          (1/2:ℝ)^(2*n+4) := by
  refine ⟨8*cellThreshold,mul_pos (by norm_num) threshold_pos,fun b u F hl hd h hF n z ↦ ?_⟩
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨G,hG⟩ := hψ.1.real_wave
  rw [hF.event h hψ hG,mul_assoc]
  have he (X : Torus b.N) : hits b.side z X = ballCount b.side z X := by
    simp only [hits,inBall,Nat.cast_ofNat,ballCount,smallBall,cellRadius,site,Pi.sub_def]
    rfl
  simp only [he]
  exact hψ.ball_tail hl hd hG n z

end CoulombBEC
