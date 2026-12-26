module

public import CoulombBEC.JointMove
public import CoulombBEC.FieldProduct
public import CoulombBEC.CanonicalEquation

/-!
# A spatial integral realization of the short-time chain, including complex ground states
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {E s ε T : ℝ} {F G : FieldFn b.N} {u : State b.N}

def jointStep (b : Box) (E s : ℝ) (F : FieldFn b.N) :=
  pointLayer b E s (jointMove b.side s F)

theorem jointStep_chain (hl : 1 < b.side / 2) (hs : 0 < s) (E : ℝ)
    (hf : MemLp F 2 volume) (n : ℕ) :
    PointChain b E s n F ((jointStep b E s)^[n] F) := by
  induction n with
  | zero => exact .zero F hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.more ⟨_,jointMove_pair b.side_pos hs (ih.right hl hs.le),EventuallyEq.rfl⟩

theorem jointStep_iter_scale {z : ℂ} (h : F =ᵐ[volume] fun X ↦ z * G X)
    (E s : ℝ) (n : ℕ) :
    (jointStep b E s)^[n] F =ᵐ[volume] fun X ↦ z * (jointStep b E s)^[n] G X := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    refine ae_of_all _ fun X ↦ ?_
    have he : jointMove b.side s ((jointStep b E s)^[n] F) X =
        z * jointMove b.side s ((jointStep b E s)^[n] G) X := by
      rw [jointMove,jointMove,← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ih] with Y hy
      rw [hy,mul_assoc]
    simp only [jointStep,pointLayer,weightedWave,Pi.mul_apply,he,mul_left_comm _ z]

theorem ComplexGround.iter_limit (h : ComplexGround b u) (hf : represents u F)
    (hl : 1 < b.side/2) (ht : 0 < T) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ n : ℕ, n*s ≤ T →
      waveSize ((jointStep b (complexForm b.side u) s)^[n] F - F) ≤ ε := by
  obtain ⟨f,hg⟩ := ground_exists b
  obtain ⟨G,hG⟩ := hg.1.real_wave
  obtain ⟨z,hz,hu⟩ := h.phase hg
  have hgf := represents_scale hG z
  rw [← show u = _ from funext hu] at hgf
  obtain ⟨hf₁,hf₂⟩ := represents_iff.mp hf
  obtain ⟨hg₁,hg₂⟩ := represents_iff.mp hgf
  have ha := fc_unique hf₁ hg₁ (hf₂.trans hg₂.symm)
  rw [h.energy_eq hg]
  filter_upwards [hg.product_limit hG hl ht he,self_mem_nhdsWithin] with s hb hs n hn
  refine le_trans (le_of_eq ?_) (hb (jointStep_chain hl hs _ hG.lp n) hn)
  unfold waveSize normSq
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [jointStep_iter_scale ha (form b.side f) s n,ha] with X hi hx
  simp only [Pi.sub_apply,hi,hx,← mul_sub,norm_mul,hz,one_mul]

end CoulombBEC
