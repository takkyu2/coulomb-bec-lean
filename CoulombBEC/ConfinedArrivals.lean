module

public import CoulombBEC.TrackedSites
public import CoulombBEC.PathMass
public import CoulombBEC.UniformField

/-!
# From simultaneous gate failure to the point-charge distribution for every ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {u : State b.N} {F G : FieldFn b.N} {f : Amp b.N} {n : ℕ} {τ : ℝ}

theorem trajectory_ground (hu : ComplexGround b u) (hF : represents u F)
    (h : Ground b f) (hf : RealWave G f) (s : ℝ) :
    (trajectoryWeight b (greenKernel b.side 1) (siteHeat b.side) (complexForm b.side u)
      s F (n:=n)) =ᵐ[volume]
      (fun X : History b.N n ↦ pointKernel b (form b.side f) s X * endPair G X) := by
  rw [hu.energy_eq h]
  have he := hF.modulus hu h hf
  filter_upwards [(time_sample b.N (n:=n) 0).quasiMeasurePreserving.ae he,
    (time_sample b.N (Fin.last (n+1))).quasiMeasurePreserving.ae he] with X h₀ h₁
  rw [trajectoryWeight,h₀,h₁]
  rfl

theorem Gate.confined (g : Gate) (hg : g.a = 1/2*g.count) {A : Torus b.N → ℝ}
    (h : Ground b f) (hf : RealWave (liftR A) f) (ha : ∀ X, 0 ≤ A X)
    (hl : 3*(g.radius+1) < b.side/2) (hd : g.density ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ g.horizon) (hL : 1 ≤ g.L)
    {t : Finset Site} (hne : t.Nonempty) (hs : disjointRegions b.side (g.radius+1) t)
    (hw : ∀ x r, 1 ≤ r → (∑ z ∈ t, if imageRadius b.side (siteDelta x z) ≤ r
          then (1:ℝ) else 0) ≤ g.L*r^2) :
    ∀ᶠ D : ℕ in atTop, ∀ S : Set (History b.N (clockInterior D)), MeasurableSet S →
      (∀ X ∈ S, ∀ z ∈ t, confinedCount b (g.radius+1) z X ≤ g.count/2*b.density) →
      (∫ X in S, pointKernel b (form b.side f) (clockStep τ D) X * endPair (liftR A) X) ≤
        Real.exp (-(g.rate*b.density*t.card)) := by
  have := hne.to_subtype
  obtain ⟨hz,hw'⟩ := measured_sites hs hL hw
  have hz' : WideSites b.side g.R (fun q : t ↦ (q:Site)) :=
    fun i j hij ↦ lt_trans (by unfold Gate.radius; linarith : 2*g.R < 2*(g.radius+1)) (hz i j hij)
  have he := g.simultaneous h hf (by linarith) hd hz' hw' hτ ht
  have hl' : 1 < b.side/2 := by linarith only [hl,g.radius_floor]
  filter_upwards [h.path_event hf ha hl' hτ
    (fun j y ↦ ∀ q : t, g.blocked j q y) he] with D hD S hS hX
  rw [← Fintype.card_coe]
  apply hD S hS
  filter_upwards [meshRadius_small b.side b.side_pos] with m hm r ρ v X hx q
  exact g.few_blocked hg ⟨r,D,ρ,m,v⟩ hm _ X (hX X hx q q.property)

end CoulombBEC
