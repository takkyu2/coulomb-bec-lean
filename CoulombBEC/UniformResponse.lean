module

public import CoulombBEC.WidthParameters
public import CoulombBEC.ComplexResponse

/-!
# Concentration of the energy-weighted density spectral probability in every box
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε P M τ t d : ℝ}
variable {ψ : Amp b.N} {S : Set (Amp b.N)}

theorem spread_uniform (M : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, ∀ b : Box, 1 ≤ b.side → D ≤ b.density →
      ∀ ψ : Amp b.N, Ground b ψ → ∀ S, Complete b S → ∀ p, p ≠ 0 →
        energy b.side p ≤ M → spread b ψ p S < ε := by
  obtain ⟨τ,R,hτ,hR,hs,hm,hu⟩ := choose_width_radius hε M
  obtain ⟨P,hP,hM,hv⟩ := choose_width_scales hu
  obtain ⟨D,hD⟩ := eventually_atTop.mp hv
  refine ⟨D,fun b hl hd ψ h S hc p hp ht ↦ ?_⟩
  have ha : radius b.side p ≤ 1 + M := by
    unfold energy at ht
    nlinarith [sq_nonneg (radius b.side p - 1)]
  have hs' : ShortMode b.side R p := ⟨hR,by linarith,
    (mul_le_mul_of_nonneg_left ha hR.le).trans hm⟩
  obtain ⟨hi,hj⟩ := hD b.density hd
  exact (spread_width h hc hl hp hs' hP hi ht hM hτ).trans_lt
    (hj _ ⟨energy_nonneg _ _,ht⟩)

/-- One threshold for all boxes, ground states, spectral resolutions and
nonzero modes in a bounded band of physical momenta. -/
theorem longitudinal_concentration (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ b : Box, 1 ≤ b.side → D ≤ b.density →
      ∀ u : State b.N, ComplexGround b u → ∀ S, Complete b S →
        ∀ p, p ≠ 0 → energy b.side p ≤ M →
          IsProbabilityMeasure (fSum (energy b.side p) (complexResponse b u p S)) ∧
          Integrable (fun x ↦ (x - peak b.side p)^2)
            (fSum (energy b.side p) (complexResponse b u p S)) ∧
          (∫ x, (x - peak b.side p)^2 ∂fSum (energy b.side p) (complexResponse b u p S)) < ε ∧
          ∀ δ : ℝ, 0 < δ → (fSum (energy b.side p) (complexResponse b u p S)).real
            {x | δ ≤ |x - peak b.side p|} < ε / δ^2 := by
  obtain ⟨D,hD⟩ := spread_uniform M hε
  refine ⟨D,fun b hl hd u hu S hc p hp ht ↦ ?_⟩
  obtain ⟨ψ,h⟩ := ground_exists b
  have hw := hD b hl hd _ h _ hc _ hp ht
  rw [hu.spectral h]
  exact ⟨fSum_probability h (Or.inl h.even) hc hp,(spread_integral h hc p).1,hw,
    fun _ hδ ↦ (spectral_window h hc p hδ).trans_lt (div_lt_div_of_pos_right hw (by positivity))⟩

theorem longitudinal_limit {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} {U : (i : ι) → Set (Amp (B i).N)} {k : ι → Wave}
    (h : ∀ i, ComplexGround (B i) (f i)) (hc : ∀ i, Complete (B i) (U i))
    (hk : ∀ i, k i ≠ 0) (hℓ : ∀ᶠ i in l, 1 ≤ (B i).side)
    (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    {K : ℝ} (hK : ∀ᶠ i in l, energy (B i).side (k i) ≤ K) :
    Tendsto (fun i ↦ ∫ x, (x - peak (B i).side (k i))^2
      ∂fSum (energy (B i).side (k i)) (complexResponse (B i) (f i) (k i) (U i))) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨D,hD⟩ := longitudinal_concentration K hε
  filter_upwards [hℓ,hd.eventually (eventually_ge_atTop D),hK] with i hl hi ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact (hD (B i) hl hi _ (h i) _ (hc i) _ (hk i) ht).2.2.1

end CoulombBEC
