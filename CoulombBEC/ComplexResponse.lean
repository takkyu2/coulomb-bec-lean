module

public import CoulombBEC.Phase
public import CoulombBEC.Invariant
public import CoulombBEC.Concentration

/-!
# Basis- and phase-independent one-sided spectral measures for arbitrary complex ground states
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset Filter Topology

namespace CoulombBEC

open scoped ENNReal

variable {b : Box} {ψ : Amp b.N} {u v : State b.N} {S T : Set (Amp b.N)}
  {p : Wave} {ε : ℝ}

theorem weight_scale (b : Box) (ψ : Amp b.N) (p : Wave) (g : Amp b.N) (a : ℝ) :
    weightAt b (a • ψ) p g = a ^ 2 * weightAt b ψ p g := by
  have hd : densityMode p (a • ψ) = a • densityMode p ψ := by
    ext x
    simp [densityMode,mul_sum]
  rw [weightAt,hd,dot_mul,weightAt,mul_pow,mul_div_assoc]

theorem ComplexGround.spectral (hu : ComplexGround b u) (h : Ground b ψ)
    (p : Wave) (S : Set (Amp b.N)) : complexResponse b u p S = response b ψ p S := by
  obtain ⟨a,c,hac,ha,hc⟩ := hu.coefficients h
  unfold complexResponse response gap
  rw [hu.energy_eq h,ha,hc]
  simp only [weight_scale,← add_mul,hac,one_mul]

theorem complex_response_invariant (hu : ComplexGround b u) (hv : ComplexGround b v)
    (hc : Complete b S) (ht : Complete b T) (p : Wave) :
    complexResponse b u p S = complexResponse b v p T := by
  obtain ⟨ψ,h⟩ := ground_exists b
  rw [hu.spectral h,hv.spectral h,response_invariant h hc ht]

theorem zero_line (h : Ground b ψ) (hc : Complete b S) (hp : p ≠ 0) :
    response b ψ p S (Set.Iic 0) = 0 := by
  rw [response,lines,Measure.sum_apply _ measurableSet_Iic]
  have hh (i : S) : (ENNReal.ofReal (weightAt b ψ p i.val) •
      Measure.dirac (gap b ψ i.val)) (Set.Iic 0) = 0 := by
    rw [smul_apply]
    by_cases hg : gap b ψ i.val ∈ Set.Iic 0
    · have he := le_antisymm (show gap b ψ i.val ≤ 0 from hg) (h.gap_nonneg hc.1 i)
      have hi := hc.1.eigen i
      have hm : Minimizes b (form b.side ψ) i.val :=
        ⟨hi.1,by rw [hi.2.2.1,mul_one]; exact sub_eq_zero.mp he⟩
      have hz : dot i.val (densityMode p ψ) = 0 := by
        rw [h.bottom.simple hm h.minimizes h.nonzero,dot_swap,dot_mul,dot_swap,h.no_elastic hp,
          mul_zero]
      simp [weightAt,hz]
    · simp [hg]
  simp only [hh,tsum_zero]

theorem one_sided_fsum (hu : ComplexGround b u) (hc : Complete b S) (hp : p ≠ 0) :
    complexResponse b u p S (Set.Iic 0) = 0 ∧
    Integrable (fun x ↦ x) (complexResponse b u p S) ∧
    (∫ x, x ∂complexResponse b u p S) = energy b.side p ∧
    IsProbabilityMeasure (fSum (energy b.side p) (complexResponse b u p S)) := by
  obtain ⟨ψ,h⟩ := ground_exists b
  rw [hu.spectral h]
  exact ⟨zero_line h hc hp,(response_first h hc p).1,
    response_fsum h (Or.inl h.even) hc _,fSum_probability h (Or.inl h.even) hc hp⟩

theorem complex_window_rate (hu : ComplexGround b u) (hc : Complete b S)
    (hℓ : 1 ≤ b.side) (hd : 1 ≤ b.density) (hp : p ≠ 0) (he : 0 < ε) :
    (fSum (energy b.side p) (complexResponse b u p S)).real {x | ε ≤ |x - peak b.side p|} ≤
      responseConstant * peak b.side p ^ 3 * b.volume * Real.sqrt (logWeight b.density) / ε ^ 2 := by
  obtain ⟨ψ,h⟩ := ground_exists b
  rw [hu.spectral h]
  exact (window_rate h (Or.inl h.even) hc hℓ hd hp he).2

theorem complex_window_limit {ι : Type*} {l : Filter ι} {B : ι → Box}
    {f : (i : ι) → State (B i).N} {U : (i : ι) → Set (Amp (B i).N)} {k : ι → Wave}
    (h : ∀ i, ComplexGround (B i) (f i))
    (hc : ∀ i, Complete (B i) (U i)) (hk : ∀ i, k i ≠ 0)
    (hℓ : ∀ᶠ i in l, 1 ≤ (B i).side) (hd : Tendsto (fun i ↦ (B i).density) l atTop)
    (hv : Tendsto (fun i ↦ (B i).volume ^ 2 * logWeight (B i).density) l (𝓝 0))
    {K : ℝ} (hK : ∀ᶠ i in l, energy (B i).side (k i) ≤ K) (he : 0 < ε) :
    Tendsto (fun i ↦ (fSum (energy (B i).side (k i))
      (complexResponse (B i) (f i) (k i) (U i))).real
      {x | ε ≤ |x - peak (B i).side (k i)|}) l (𝓝 0) := by
  choose ψ hψ using fun i ↦ ground_exists (B i)
  have hh := window_limit hψ (fun i ↦ Or.inl (hψ i).even) hc hk hℓ hd hv hK he
  simp_rw [fun i ↦ (h i).spectral (hψ i)]
  exact hh

end CoulombBEC
