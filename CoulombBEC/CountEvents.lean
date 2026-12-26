module

public import CoulombBEC.RegionalCounts
public import CoulombBEC.DepletedRegions
public import CoulombBEC.ComplexTrial
public import CoulombBEC.LocalObservables

/-!
# Measurability and comparison of sharp ball counts with the smooth region count
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {t : Finset Site} {R : ℝ} {p : Pricing} {u v : State b.N}
    {A F : FieldFn b.N} {ψ : Amp b.N}

theorem spaced_eq : disjointRegions b.side R t ↔ Spaced b.side R t := by
  simp only [disjointRegions,Spaced,Nat.cast_ofNat,imageRadius,siteRadius,siteDelta]

theorem particle_eq (b : Box) (R : ℝ) (t : Finset Site) (X : Torus b.N) :
    particleCount b.side R t X = ∑ z ∈ t, localHits b R z X := by
  simp only [particleCount,localHits,reached,imageRadius,siteRadius,Nat.cast_ofNat,site,siteDelta,Pi.sub_def]
  rfl

theorem particle_meas (b : Box) (R : ℝ) (t : Finset Site) :
    Measurable (particleCount (N:=b.N) b.side R t) := by
  rw [funext (particle_eq b R t)]
  refine Finset.measurable_fun_sum _ fun z _ ↦ Finset.measurable_fun_sum _ fun i _ ↦ ?_
  refine Measurable.ite (measurableSet_le ?_ measurable_const) measurable_const measurable_const
  exact ((siteRadius_cont b.side).comp ((continuous_site i).sub continuous_const)).measurable

theorem particle_bound (ht : Spaced b.side R t) (X : Torus b.N) :
    0 ≤ particleCount b.side R t X ∧ particleCount b.side R t X ≤ (b.N:ℝ) := by
  rw [particle_eq]
  constructor
  · exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ reached_nn ..
  simp only [localHits]
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) fun i _ ↦ ht.count b.side_pos le_rfl (site X i)).trans ?_
  simp

theorem particle_int (ht : Spaced b.side R t) (ha : MemLp A 2 volume) :
    Integrable (fun X ↦ particleCount b.side R t X * ‖A X‖ ^ 2) volume := by
  refine Integrable.bdd_mul (c:=(b.N:ℝ)) (normSq_int ha)
    (particle_meas b R t).aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (particle_bound ht X).1]
  exact (particle_bound ht X).2

theorem represents.mass_full (ha : represents u A)
    (hr : Domain b.side (realPart u)) (hi : Domain b.side (imagPart u)) :
    normSq A = complexMass u := by
  obtain ⟨ha,he⟩ := represents_iff.mp ha
  rw [← (fourier_mass ha).tsum_eq,he,complexMass,mass,mass,← hr.1.tsum_add hi.1]
  exact tsum_congr fun k ↦ complex_sq_re_im (u k)

end CoulombBEC
