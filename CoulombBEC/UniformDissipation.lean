module

public import CoulombBEC.DissipationWindow

/-!
# Arbitrarily small remainder in the self-transfer estimate at fixed width
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

namespace Walk

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N}

variable {ι : Type*} {l : Filter ι} {B : ι → Box} {f : (i : ι) → Amp (B i).N}
    {G : (i : ι) → FieldFn (B i).N} {W δ : ℝ}

theorem uniform_dissipation (h : ∀ i, Ground (B i) (f i)) (hw : ∀ i, RealWave (G i) (f i))
    (hl : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hW : 0 < W) {ε : ℝ} (he : 0 < ε) (M K : ℝ) :
    ∀ᶠ i in l, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ E : ℝ,
      ∀ᶠ j in refinements (B i) τ E (G i), Local j E W M K ε := by
  have ht : Tendsto (fun x : ℝ ↦ M*x + (M*x+x)*localBill) (𝓝[>] 0) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ ↦ M*x + (M*x+x)*localBill) := by fun_prop
    simpa only [mul_zero,add_zero,zero_mul] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η,hs,hη⟩ := ((ht.eventually (gt_mem_nhds he)).and self_mem_nhdsWithin).exists
  have hp : 0 < η := hη
  obtain ⟨C,hC,hg⟩ := bounded_motion h hw hl hd hW (margin_pos hp)
  have hn : Tendsto (fun i ↦ Turn.driftRemainder M K localBill η C (B i).density) l
      (𝓝 (M*η + (M*η+η)*localBill)) := by
    simpa only [Turn.driftRemainder,add_zero] using
      ((tendsto_const_nhds (x:=(M*C+2*K*η)^2*(M*4)/η)).div_atTop hd).const_add
        (M*η + (M*η+η)*localBill)
  filter_upwards [hg,window_step h hw hl hd hW.le,hn.eventually_le_const hs] with i hi hj hk
  intro τ hτ ht E
  exact grid_local (hw i).lp hτ ht hp hC hi hj hk

end Walk

end CoulombBEC
