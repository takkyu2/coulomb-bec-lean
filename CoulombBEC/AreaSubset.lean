module

public import CoulombBEC.AreaCount
public import CoulombBEC.RegionalEstimate
public import CoulombBEC.RareAlternatives

/-!
# Separated subfamilies and the local shortage alternative
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {ℓ L R : ℝ} {z : Q → Site}
    {p : Pricing} {ψ : Amp b.N} {F : FieldFn b.N}

def WideSites (ℓ R : ℝ) (z : Q → Site) : Prop :=
  ∀ q r, q ≠ r → 2*R < siteRadius ℓ (z q-z r)

omit [Fintype Q] in
theorem WideSites.inj (h : WideSites ℓ R z) (hr : 0 < R) : Function.Injective z := by
  intro q r he
  by_contra hh
  have a := h q r hh
  rw [he,sub_self,siteRadius_zero] at a
  linarith

omit [Fintype Q] in
theorem WideSites.apart (h : WideSites ℓ R z) (hr : 40 ≤ R)
    (s : Finset Q) (x : Site) :
    ApartSites ℓ (fun q : s ↦ z q + x) := by
  intro q r hqr
  rw [add_sub_add_right_eq_sub]
  exact lt_trans (by linarith : 1 < 2*R) (h q r (fun he ↦ hqr (Subtype.ext he)))

theorem AreaCount.sub (h : AreaCount ℓ L z) (s : Finset Q) (x : Site) :
    AreaCount ℓ L (fun q : s ↦ z q + x) := by
  refine ⟨h.scale,fun y r hr ↦ ?_⟩
  have he (q : Q) : y-(z q+x) = (y-x)-z q := by abel
  simp only [he]
  change ∑ q ∈ s.attach, reached ℓ r (y-x-z q) ≤ _
  rw [sum_attach s (fun q ↦ reached ℓ r (y-x-z q))]
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ ↦ reached_nn ..)).trans
    (h.count (y-x) r hr)

omit [Fintype Q] in
theorem Ground.sparse_sites (h : Ground b ψ) (hF : RealWave F ψ)
    (hp : OuterScale p R) (hd : 1 ≤ b.density) (hl : R < b.side/2)
    (hz : WideSites b.side R z) {s : Finset Q} (hs : s.Nonempty) :
    (positionLaw F).real {X | ∀ q ∈ s, localHits b R (z q) X ≤ deficitRate p R*b.density} ≤
      Real.exp (-(2*deficitRate p R*b.density*s.card)) := by
  classical
  let := hF.law_finite
  let t := s.image z
  have hi := (hz.inj (by linarith only [hp.size])).injOn (s:=s)
  have ht : Spaced b.side R t := by
    intro x hx y hy hxy
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    obtain ⟨r,_,rfl⟩ := mem_image.mp hy
    exact hz q r (fun he ↦ hxy (congrArg z he))
  have he := h.region_probability hF hp hd hl ht (hs.image z)
  rw [← hF.prob_event (measurableSet_le (particle_meas b R t) measurable_const),
    show t.card = s.card from card_image_of_injOn hi] at he
  refine (measureReal_mono ?_).trans he
  intro X hX
  change particleCount b.side R (s.image z) X ≤ _
  rw [particle_eq,sum_image hi]
  exact (sum_le_sum fun q hq ↦ hX q hq).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

end CoulombBEC
