module

public import CoulombBEC.EndpointApprox

/-!
# Approximation by strictly positive finite symmetric homogeneous waves
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

variable {N : ℕ} {m : ℕ+} {ε : ℝ} {g : Torus N → ℝ}
    {b : Box} {f : Amp b.N} {A : Torus b.N → ℝ}

def gridWave (g : Torus N → ℝ) (m : ℕ+) (x : Sites N m) := g (meshConfig x)

def meshLift (f : Sites N m → ℝ) := stepLift (meshLabels m.val) f

structure GridEndpoint (u : Sites N m → ℝ) : Prop where
  pos : ∀ x, 0 < u x
  symmetric : ∀ (σ : Equiv.Perm (Fin N)) x, u (x ∘ σ) = u x
  homogeneous : ∀ (j : Cell m.val) x, u (x + fun _ ↦ j) = u x

theorem PureEndpoint.grid (h : PureEndpoint g) (m : ℕ+) : GridEndpoint (gridWave g m) := by
  refine ⟨fun _ ↦ h.pos _,fun σ x ↦ h.symmetric σ (meshConfig x),fun j x ↦ ?_⟩
  rw [gridWave,map_add]
  exact h.homogeneous (meshSite j) _

theorem meshLift_lp (u : Sites N m → ℝ) : MemLp (meshLift u) 2 volume :=
  (configuration_mesh m.val N).lp (fun j ↦ (u j:ℂ)) _

theorem meshLift_size (u : Sites N m → ℝ) : waveSize (meshLift u) = rms u :=
  (configuration_mesh m.val N).step_size u

theorem gridWave_close (hg : Continuous g) (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop, waveSize (meshLift (gridWave g m) - liftR g) ≤ ε := by
  filter_upwards [configuration_close
    (show Continuous (fun p : Torus N × Torus N ↦ g p.1) from hg.comp continuous_fst) he]
    with m hm
  apply waveSize_cap _ he.le
  refine ae_of_all _ fun X ↦ ?_
  simp only [Pi.sub_apply,meshLift,stepLift,gridWave,liftR,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact hm X X

theorem Ground.grid_endpoint (h : Ground b f) (hf : RealWave (liftR A) f)
    (ha : ∀ X, 0 ≤ A X) (he : 0 < ε) :
    ∀ᶠ m : ℕ+ in atTop, ∃ u : Sites b.N m → ℝ, GridEndpoint u ∧
      waveSize (meshLift u - liftR A) ≤ ε := by
  obtain ⟨g,hg,hd⟩ := h.continuous_endpoint hf ha (half_pos he)
  filter_upwards [gridWave_close hg.cont (half_pos he)] with m hm
  exact ⟨_,hg.grid m,(waveSize_triangle (meshLift_lp _) hg.lp hf.lp).trans
    ((add_le_add hm hd).trans_eq (add_halves _))⟩

end CoulombBEC
