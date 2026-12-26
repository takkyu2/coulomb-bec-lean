module

public import CoulombBEC.PositiveSampling

/-!
# A single spatial rule for each compact family of continuous tests
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}

def Accurate (b : Box) (δ ε : ℝ) (F : Site → Site → Site → ℝ) :=
  ∀ {I : Type} [Fintype I] {z : I → Site} {m : I → ℝ}, SiteRule b δ z m →
    ∀ x y, |sampleSum z m (F x y) - b.volume * ∫ r, F x y r| ≤ ε

theorem eventually_accurate {F : Site → Site → Site → ℝ}
    (hf : Continuous (fun p : (Site × Site) × Site ↦ F p.1.1 p.1.2 p.2)) (he : 0 < ε) (b : Box) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Accurate b δ ε F := by
  have hv := b.vol_pos
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp hu _ (div_pos he hv)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)] with r hr
  intro I _ z m h x y
  have hc : Continuous (F x y) := hf.comp
    ((continuous_const (y:=(x,y))).prodMk continuous_id)
  refine (h.error hc (div_pos he hv) ?_).trans (by rw [mul_div_cancel₀ _ hv.ne'])
  intro u v huv
  have h0 : dist ((x,y),v) ((x,y),u) < δ := by
    rw [Prod.dist_eq,dist_self,dist_comm v u]
    exact max_lt hδ (huv.trans hr)
  exact (Real.dist_eq _ _ ▸ hd h0).le

theorem sample_exists {P : {I : Type} → [Fintype I] → (I → Site) → (I → ℝ) → Prop}
    (h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {I : Type} [Fintype I] {z : I → Site} {m : I → ℝ},
      SiteRule b δ z m → P z m) :
    ∃ s : Finset Site, ∃ m : s → ℝ, P (fun y : s ↦ (y:Site)) m := by
  have hp : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,he⟩ := (hp.and h).exists
  obtain ⟨s,W,hw⟩ := site_cover hδ
  exact ⟨s,_,he (hw.rule b)⟩

end CoulombBEC
