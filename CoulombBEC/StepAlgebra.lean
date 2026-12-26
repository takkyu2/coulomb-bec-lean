module

public import CoulombBEC.LayerConsistency

/-!
# Linearity, existence and stability of step products
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {E s ε : ℝ} {n : ℕ} {f : Amp b.N}
    {F G H K : FieldFn b.N} {N : ℕ}

theorem PointStep.left (h : PointStep b E s F G) : MemLp F 2 volume := by
  obtain ⟨_,hk,_⟩ := h
  exact hk.start

theorem PointStep.right (h : PointStep b E s F G) (hl : 1 < b.side/2) (hs : 0 ≤ s) :
    MemLp G 2 volume := by
  obtain ⟨_,hk,hG⟩ := h
  exact (memLp_congr_ae hG).mpr (point_layer_lp hl hs E hk.finish)

theorem point_step_exists (E : ℝ) (hs : 0 ≤ s) (hf : MemLp F 2 volume) :
    ∃ G, PointStep b E s F G := by
  obtain ⟨H,hh⟩ := heat_exists b.side hs hf
  exact ⟨_,H,hh,EventuallyEq.rfl⟩

theorem PointStep.sub (h : PointStep b E s F G) (h' : PointStep b E s H K) :
    PointStep b E s (F-H) (G-K) := by
  obtain ⟨A,ha,hg⟩ := h
  obtain ⟨B,hb,hk⟩ := h'
  refine ⟨A-B,⟨ha.start.sub hb.start,ha.finish.sub hb.finish,fun k ↦ ?_⟩,?_⟩
  · exact (fc_sub ha.finish hb.finish k).trans (by
      rw [ha.modes,hb.modes,← mul_sub,← fc_sub ha.start hb.start];rfl)
  filter_upwards [hg,hk] with X hx hy
  simp only [Pi.sub_apply,hx,hy,pointLayer,weightedWave,Pi.mul_apply,mul_sub]

theorem PointChain.right (h : PointChain b E s n F G) (hl : 1 < b.side/2) (hs : 0 ≤ s) :
    MemLp G 2 volume := by
  cases h with
  | zero _ hh => exact hh
  | more _ hh => exact hh.right hl hs

theorem point_chain_exists (E : ℝ) (hl : 1 < b.side/2) (hs : 0 ≤ s)
    (hf : MemLp F 2 volume) (n : ℕ) : ∃ G, PointChain b E s n F G := by
  induction n with
  | zero => exact ⟨F,.zero _ hf⟩
  | succ n ih =>
    obtain ⟨G,hg⟩ := ih
    obtain ⟨H,hh⟩ := point_step_exists (b:=b) E hs (hg.right hl hs)
    exact ⟨H,hg.more hh⟩

theorem zero_weight (F : FieldFn N) : weightedWave 0 F = F := by
  funext X
  simp [weightedWave,expWeight,complexifyField]

theorem Bottom.chain_bound (h : Bottom b E) (hl : 1 < b.side/2) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ {n F G}, PointChain b E s n F G →
      waveSize G ≤ Real.exp (n*s*ε)*waveSize F := by
  have h₀ : TestFloor b.side E (pointEnergy b - realDir b.side 0) := by
    have hz : realDir b.side (0 : Torus b.N → ℝ) = 0 := by
      funext X
      change realDir b.side (fun _ : Torus b.N ↦ (0:ℝ)) X = 0
      simp [realDir,axisD_const]
    rw [hz,sub_zero]
    exact h.test_floor (green_kernel zero_lt_one hl)
  obtain ⟨δ,hδ,hh⟩ := h₀.point_chain (BoxSmooth.const _ 0) hl he
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds]
    with t ht ht' n F G hg
  have hm := hh t ⟨le_of_lt ht,ht'.le⟩ hg
  rw [zero_weight,zero_weight,sub_self,zero_add] at hm
  exact waveSize_bound (Real.exp_pos _).le hm

end CoulombBEC
