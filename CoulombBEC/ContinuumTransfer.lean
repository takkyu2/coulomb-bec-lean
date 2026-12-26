module

public import CoulombBEC.PathQuadrature
public import CoulombBEC.FineEndpoint

/-!
# Transferring lattice events back to genuine point-charge weights
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
open scoped BigOperators

variable {b : Box} {f : Amp b.N} {A : Torus b.N → ℝ} {τ : ℝ}

theorem Ground.path_approximation (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2) (hτ : 0 < τ)
    {P : PathGrid b τ → Prop}
    (hP : ∀ᶠ j in refinements b τ (form b.side f) (liftR A), P j) :
    ∀ᶠ D : ℕ in atTop, ∀ S : Set (History b.N (clockInterior D)), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ+ in atTop, ∃ r ρ : ℝ, ∃ u : Sites b.N m → ℝ,
        P ⟨r,D,ρ,m,u⟩ ∧ GroundMesh b (form b.side f) (clockStep τ D) ρ m u r ∧
        |(∫ X in S, pointKernel b (form b.side f) (clockStep τ D) X * endPair (liftR A) X) -
          ∫ X in S, ensemble b (form b.side f) (clockStep τ D) ρ u (roundPath m X)| ≤ ε := by
  obtain ⟨r,hR⟩ := (h.fine_event hf ha hl hτ hP).exists
  filter_upwards [hR] with D hD S ε he
  let E := form b.side f
  let s := clockStep τ D
  have hs : 0 < s := by unfold s clockStep; positivity
  obtain ⟨M,hm,hM⟩ := capKernel_major hl E hs (clockInterior D)
  obtain ⟨ρ,hρ,hp,hc⟩ := (hD.and (Eventually.and self_mem_nhdsWithin
    (Metric.tendsto_nhds.mp (capDensity_limit hl E hs hf.lp S) _ (half_pos he)))).exists
  rw [Real.dist_eq,abs_sub_comm] at hc
  let δ := (ε/2)/(1+2*M)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hρ δ hd,history_close (cappedKernel_cont (n:=clockInterior D)
    b E hs hp) hd] with m hu hk
  obtain ⟨u,hu,hg,hv⟩ := hu
  refine ⟨r,ρ,u,hu,hg,?_⟩
  have hq := pathSpace_error hs hp hf.lp (hf.mass_eq.trans h.2.2.1) hg.1 hg.2.1 hd hm
    (hM ρ) hk hv S
  rw [show (1+2*M)*δ = ε/2 by unfold δ; rw [mul_div_cancel₀ _ (by positivity)]] at hq
  exact (abs_sub_le _ _ _).trans ((add_le_add hc.le hq).trans_eq (add_halves _))

end CoulombBEC
