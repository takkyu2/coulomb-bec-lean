module

public import CoulombBEC.FieldAlternatives
public import CoulombBEC.PhysicalField

/-!
# Stable spatial conditions at the endpoint of a path
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {Q : Type} [Fintype Q] {b : Box} {L R M : ℝ} {z : Q → Site}
    {ψ : Amp b.N} {F : FieldFn b.N} {p : Pricing} {t w : Finset Space}

def ReadySite (b : Box) (R c M : ℝ) (t : Finset Space) (z : Site) (X : Torus b.N) : Prop :=
  c*b.density ≤ localHits b R z X ∧ localDensity b z X ≤ M ∧
    ∀ v ∈ t, |fieldIncrement b z v X| ≤ M

def readyLevel (p : Pricing) (R L : ℝ) (w : Finset Space) :=
  let H := netFactor (R+1) * (fieldLevel p.s L (probePart p R w) +
    signalCost (R+1) * massLevel p L)
  max (massLevel p L) (H+H)

theorem readyLevel_pos (p : Pricing) (R L : ℝ) (w : Finset Space) :
    0 < readyLevel p R L w :=
  (massLevel_pos p L).trans_le (le_max_left ..)

theorem ready_of_quiet (p : Pricing) (L : ℝ) (hr : 40 ≤ R)
    (hl : 3*(R+1) < b.side/2) (hw : ProbeCover R w) (hn : ProbeNet t)
    {x : Site} {X : Torus b.N} (he : ∀ j, ¬ fieldAlert p b R L w t x j X) :
    ReadySite b R (deficitRate p R) (readyLevel p R L w) t x X := by
  have hl' : 1 < b.side/2 := by linarith
  have h₀ : deficitRate p R*b.density < localHits b R x X := lt_of_not_ge (he none)
  have h₁ (y) (hy : y ∈ w) : localDensity b (x + shiftBy b.side y) X ≤ massLevel p L :=
    (lt_of_not_ge (he (some (⟨y,hy⟩,none)))).le
  refine ⟨h₀.le,?_,fun v hv ↦ ?_⟩
  · have h₁' := h₁ 0 hw.zero
    rw [shiftBy_zero,add_zero] at h₁'
    exact h₁'.trans (le_max_left ..)
  obtain ⟨y,hy,ho⟩ := hw.occupied hl' h₀
  let a := x + shiftBy b.side y
  let M₀ := fieldLevel p.s L (probePart p R w)
  have ht (u) (hu : u ∈ t) : |fieldIncrement b a u X| ≤ M₀ :=
    le_of_not_gt fun hm ↦ he (some (⟨y,hy⟩,some ⟨u,hu⟩)) ⟨ho,hm.le⟩
  have ha : siteRadius b.side (a-x) ≤ R := by
    unfold a
    rw [add_sub_cancel_left,radius_shiftBy b.side_pos ((hw.size y hy).trans_lt (by linarith))]
    exact hw.size y hy
  have hr' : 1 ≤ R+1 := by linarith
  have hh (m : Site) (hm : siteRadius b.side (m-x) ≤ 1/8) :
      |smoothPotential b X m - smoothPotential b X a| ≤
        netFactor (R+1) * (M₀ + signalCost (R+1)*massLevel p L) :=
    (localOffset_bound hr' hl hn a X (fieldLevel_pos ..).le ht m
      ((siteRadius_sub b.side_pos m a x).trans (by linarith only [ha,hm]))).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (h₁ y hy) (signalCost_nn hr'))) (netFactor_pos _).le)
  exact (abs_sub_le _ (smoothPotential b X a) _).trans
    ((add_le_add (hh _ (radius_probe hl' x (hn.size v hv)))
      ((abs_sub_comm ..).le.trans (hh x (by simp)))).trans (le_max_right ..))

theorem Ground.unready_sites [Nonempty Q] (h : Ground b ψ) (hF : RealWave F ψ)
    (hp : OuterScale p R) (hl : 3*(R+1) < b.side/2) (hd : 1 ≤ b.density)
    (hz : WideSites b.side R z) (hw : ProbeCover R w) (hn : ProbeNet t)
    (ha : AreaCount b.side L z)
    (hd' : witnessScale (Fintype.card (Alert w t)) (fixedRate p R w) ≤ b.density)
    {D : Set (Torus b.N)}
    (he : ∀ X ∈ D, ∀ q, ¬ ReadySite b R (deficitRate p R) (readyLevel p R L w) t (z q) X) :
    (positionLaw F).real D ≤ Real.exp (-(witnessRate (Fintype.card (Alert w t))
      (fixedRate p R w)*b.density*Fintype.card Q)) := by
  have hr : 0 < R := by linarith only [hp.size]
  let := hF.law_finite
  refine rare_alternatives (fixedRate_pos hr hw p) hd'
    (fun q ↦ fieldAlert p b R L w t (z q)) D ?_
    (h.alerts hF hp (by linarith) hd hz hw hn ha)
  intro X hX q
  by_contra! hn'
  exact he X hX q (ready_of_quiet p L hp.size hl hw hn hn')

end CoulombBEC
