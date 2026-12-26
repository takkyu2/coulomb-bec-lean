module

public import CoulombBEC.PointLayer

/-!
# An arbitrarily small loss in a uniform one-step operator bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {L ε s : ℝ} {F G : FieldFn b.N} {U : Torus b.N → ℝ}

theorem TestFloor.point_step (h : TestFloor b.side L (pointEnergy b - realDir b.side U))
    (hu : BoxSmooth b.side U) (hl : 1 < b.side/2) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, ∀ {F G : FieldFn b.N}, HeatPair b.side t F G →
      ∀ E, normSq (weightedWave U (pointLayer b E t G)) ≤
        Real.exp (t*(E-L+ε))^2 * normSq (weightedWave U F) := by
  let A := L-ε
  have hp := b.side_pos
  obtain ⟨W,hw,hp',ht⟩ := h.smooth_below (hu.real_cont hp) hl (half_pos he)
  have hy : BoxSmooth b.side (fun X ↦ -A + W X) := (BoxSmooth.const _ _).add hw
  have hk : TestFloor b.side (ε/2) ((fun X ↦ -A + W X) - realDir b.side U) := by
    have hz := ht.shift hp (-A)
    rw [show (L - ε/2 + -A) = ε/2 by unfold A;ring] at hz
    simpa only [Pi.sub_def,add_sub_assoc] using hz
  obtain ⟨δ,hδ,hh⟩ := hk.heat_bound (half_pos he) hu hy hp
  refine ⟨δ,hδ,fun t ht F G hg E ↦ ?_⟩
  rw [show E-L+ε = E-A by unfold A;ring]
  exact (weighted_layer_le hl ht.1 E (hu.cont hp) (hw.cont hp) hp' hg.finish A).trans
    (mul_le_mul_of_nonneg_left (hh t ht hg) (sq_nonneg _))

def PointStep (b : Box) (E s : ℝ) (F G : FieldFn b.N) : Prop :=
  ∃ H, HeatPair b.side s F H ∧ G =ᵐ[volume] pointLayer b E s H

inductive PointChain (b : Box) (E s : ℝ) : ℕ → FieldFn b.N → FieldFn b.N → Prop where
  | zero (F : FieldFn b.N) (hf : MemLp F 2 volume) : PointChain b E s 0 F F
  | more {n F G H} : PointChain b E s n F G → PointStep b E s G H → PointChain b E s (n+1) F H

theorem TestFloor.point_chain (h : TestFloor b.side L (pointEnergy b - realDir b.side U))
    (hu : BoxSmooth b.side U) (hl : 1 < b.side/2) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc 0 δ, ∀ {n E F G}, PointChain b E t n F G →
      normSq (weightedWave U G) ≤ Real.exp (n*t*(E-L+ε))^2 * normSq (weightedWave U F) := by
  obtain ⟨δ,hδ,hh⟩ := h.point_step hu hl he
  refine ⟨δ,hδ,fun t ht n E F G hfg ↦ ?_⟩
  induction hfg with
  | zero => simp
  | @more n F G Z _ hz ih =>
    obtain ⟨K,hk,hZ⟩ := hz
    have he' : normSq (weightedWave U Z) = normSq (weightedWave U (pointLayer b E t K)) :=
      integral_congr_ae (hZ.mono fun X hX ↦ by simp only [weightedWave,Pi.mul_apply,hX])
    rw [he']
    refine (hh t ht hk E).trans ((mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans_eq ?_)
    rw [← mul_assoc,← mul_pow,← Real.exp_add,Nat.cast_add,Nat.cast_one]
    congr 3
    ring

end CoulombBEC
