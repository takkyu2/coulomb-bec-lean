module

public import CoulombBEC.PositiveGround
public import CoulombBEC.Crowding
public import CoulombBEC.HeatClosure

/-!
# Symmetry of finite Fourier approximations to the oriented ground wave
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {b : Box} {f : Amp b.N} {F : FieldFn b.N}

def orderSites (σ : Equiv.Perm (Fin N)) (X : Torus N) : Torus N :=
  fun a ↦ X (σ a.1,a.2)

theorem character_order (σ : Equiv.Perm (Fin N)) (k : Config N) (X : Torus N) :
    character (relabel σ k) (orderSites σ X) = character k X := by
  rw [character_formula,character_formula,Fintype.prod_prod_type,Fintype.prod_prod_type]
  exact Equiv.prod_comp σ (fun i ↦ ∏ j, fourier (k i j) (X (i,j)))

theorem dampApprox_eval {ℓ : ℝ} (hl : 0 < ℓ) (F : FieldFn N) (r : ℝ) (X : Torus N) :
    dampApprox hl F 0 r X = ∑ k ∈ (free_sublevel_finite hl (coreIndex r)).toFinset,
      dampMode ℓ k (fc F k) 0 X := by
  unfold dampApprox dampCut
  exact Finset.sum_apply _ _ _

theorem Ground.approx_order (h : Ground b f) (hf : RealWave F f)
    (r : ℝ) (σ : Equiv.Perm (Fin b.N)) (X : Torus b.N) :
    dampApprox b.side_pos F 0 r (orderSites σ X) = dampApprox b.side_pos F 0 r X := by
  rw [dampApprox_eval,dampApprox_eval]
  symm
  refine sum_equiv (relabel σ) ?_ ?_
  · simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,relabel_free,implies_true]
  · intro k _
    have hp : f (relabel σ k) = f k := h.2.1 σ k
    simp only [dampMode,dampCoeff,relabel_free,hf.formula,hp,Pi.smul_apply,character_order]

theorem Ground.approx_shift (h : Ground b f) (hf : RealWave F f)
    (r : ℝ) (z : Site) (X : Torus b.N) :
    dampApprox b.side_pos F 0 r (X+coShift b.N z) = dampApprox b.side_pos F 0 r X := by
  rw [dampApprox_eval,dampApprox_eval]
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hk : totalMomentum k = 0
  · simp only [dampMode,Pi.smul_apply,character_translate,wave_coShift,hk,wave_zero,mul_one]
  · simp [dampMode,hf.formula,h.rest k hk]

structure PureEndpoint (g : Torus N → ℝ) : Prop where
  pos : ∀ X, 0 < g X
  cont : Continuous g
  symmetric : ∀ (σ : Equiv.Perm (Fin N)) X, g (orderSites σ X) = g X
  homogeneous : ∀ (z : Site) X, g (X + coShift N z) = g X

theorem Ground.soft_endpoint (h : Ground b f) (hf : RealWave F f)
    (r : ℝ) {ε : ℝ} (he : 0 < ε) :
    PureEndpoint (fun X ↦ ‖dampApprox b.side_pos F 0 r X‖ + ε) := by
  have hc : Continuous (dampApprox b.side_pos F 0 r) :=
    ((cutArc b.side_pos _ (fc F)).smooth 0).cont b.side_pos
  exact ⟨fun X ↦ by positivity,hc.norm.add continuous_const,
    fun σ X ↦ by rw [h.approx_order hf],fun z X ↦ by rw [h.approx_shift hf]⟩

end CoulombBEC
