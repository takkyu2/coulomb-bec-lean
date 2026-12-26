module

public import CoulombBEC.UsableSite
public import CoulombBEC.UniformShortage

/-!
# Local square oscillation of the neutral point field in the canonical law
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

theorem measured_sites {b : Box} {R L : ℝ} {t : Finset Site}
    (ht : disjointRegions b.side R t) (hL : 1 ≤ L)
    (ha : ∀ x r, 1 ≤ r → (∑ z ∈ t, if imageRadius b.side (siteDelta x z) ≤ r
        then (1:ℝ) else 0) ≤ L*r^2) :
    WideSites b.side R (fun q : t ↦ (q:Site)) ∧
      AreaCount b.side L (fun q : t ↦ (q:Site)) := by
  refine ⟨fun q r hqr ↦ (spaced_eq.mp ht) q q.property r r.property
    (fun he ↦ hqr (Subtype.ext he)),hL,fun x r hr ↦ ?_⟩
  change ∑ q ∈ t.attach, reached b.side r (x-q) ≤ _
  rw [sum_attach t (fun q ↦ reached b.side r (x-q))]
  exact ha x r hr

theorem uniform_field :
    ∃ R : ℝ, 40 ≤ R ∧ ∀ T L : ℝ, 1 ≤ T → 1 ≤ L →
      ∃ B D c : ℝ, 0 < B ∧ 1 ≤ D ∧ 0 < c ∧ ∀ b : Box,
        3*(T+R) < b.side/2 → D ≤ b.density →
        ∃ G : UnitAddTorus (Fin 3) → ℝ,
          MemLp (fun x ↦ (G x:ℂ)) 2 (Measure.pi fun _ ↦ AddCircle.haarAddCircle) ∧
          (∀ q : Wave, (∫ x : UnitAddTorus (Fin 3),
            (∏ a, fourier (-q a) (x a)) * (G x:ℂ) ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) =
            ((green b.side q / b.volume:ℝ):ℂ)) ∧
          ∀ (u : State b.N) F, ComplexGround b u → represents u F →
          ∀ t : Finset (UnitAddTorus (Fin 3)), t.Nonempty → disjointRegions b.side R t →
          (∀ x r, 1 ≤ r → (∑ z ∈ t, if imageRadius b.side (siteDelta x z) ≤ r
            then (1:ℝ) else 0) ≤ L*r^2) →
          ∀ A : Set (UnitAddTorus (Axis b.N)), MeasurableSet A → (∀ X ∈ A, ∀ z ∈ t, ∀ a : ℝ, B ≤
            b.volume * ∫ x in {x | imageRadius b.side (siteDelta x z) ≤ T},
              ((∑ i : Fin b.N, G (siteDelta (fun j ↦ X (i,j)) x)) / b.density - a)^2
                ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle)) →
          (∫ X in A, ‖F X‖^2 ∂boxHaar b.N) ≤ Real.exp (-(c*b.density*t.card)) := by
  obtain ⟨p⟩ := pricing_exists
  obtain ⟨R,hR⟩ := outer_scale p
  have hr : 0 < R := by linarith only [hR.size]
  obtain ⟨w,hw⟩ := cover_exists hr.le
  obtain ⟨t,hn⟩ := probeNet_exists
  refine ⟨R,hR.size,fun T L hT hL ↦ ?_⟩
  let M := readyLevel p R L w
  let n := Fintype.card (Alert w t)
  let a := fixedRate p R w
  refine ⟨|variationPrice T*M^2| + 1,max 1 (witnessScale n a),witnessRate n a,
    by positivity,le_max_left ..,witnessRate_pos Fintype.card_pos (fixedRate_pos hr hw p),
    fun b hl hd ↦ ?_⟩
  have hu := green_kernel (b:=b) zero_lt_one (by linarith : 1 < b.side/2)
  refine ⟨greenKernel b.side 1,hu.lp,fun q ↦ ?_,?_⟩
  · simpa only [siteCoeff,wave_product,Pi.neg_apply] using! hu.symbol q
  intro u F h hF s hs ht ha A hA he
  have : Nonempty s := by obtain ⟨q,hq⟩ := hs;exact ⟨⟨q,hq⟩⟩
  obtain ⟨hz,hy⟩ := measured_sites ht hL ha
  obtain ⟨ψ,hψ⟩ := ground_exists b
  obtain ⟨H,hH⟩ := hψ.1.real_wave
  rw [hF.event h hψ hH,← hH.prob_event hA,← Fintype.card_coe]
  refine hψ.unready_sites hH hR (by linarith) ((le_max_left ..).trans hd) hz hw hn hy
    ((le_max_right ..).trans hd) ?_
  intro X hX q hq
  have hu' : |variationPrice T*M^2| + 1 ≤ fieldOscillation b T q X :=
    he X hX q q.property (zeroReference b q X)
  have he' := field_bound hT (by linarith : 3*T < b.side/2) hn q X hq.2.1 hq.2.2
  exact (lt_irrefl _ ((lt_add_one _).trans_le (hu'.trans (he'.trans (le_abs_self _)))))

end CoulombBEC
