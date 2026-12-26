module

public import CoulombBEC.FreeEndpoint

/-!
# One-step and terminal defect estimates for normalized endpoints
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real
variable {b : Box} {f : Amp b.N} {F : FieldFn b.N} {ε δ s E : ℝ} {m : ℕ+}

def gridFree (ℓ s : ℝ) (m : ℕ+) {N : ℕ} :=
  gridMatrix (N:=N) (twistedHeat ℓ s 0) m

def gridStep (b : Box) (E s ρ : ℝ) (m : ℕ+) :=
  gridMatrix (twistedStep b.side s 0 (capWeight b E s ρ)) m

def GroundMesh (b : Box) (E s ρ : ℝ) (m : ℕ+) (u : Sites b.N m → ℝ) (ε : ℝ) :=
  GridEndpoint u ∧ rms u = 1 ∧
  MatrixCap (gridStep b E s ρ m) (exp s) ∧
  MatrixCap (gridFree b.side s m (N:=b.N)) (exp 1) ∧
  rms (matAvg (gridStep b E s ρ m) u - u) ≤ s * ε ∧
  rms (matAvg (gridFree b.side s m) u - u) ≤ ε

theorem Ground.step_defect (h : Ground b f) (hf : RealWave F f) (hl : 1 < b.side/2)
    (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop,
      ∀ u : Sites b.N m → ℝ, rms u = 1 → waveSize (meshLift u - F) ≤ s*ε/(4*(exp s+1)) →
        rms (matAvg (gridStep b (form b.side f) s ρ m) u - u) ≤ s*ε := by
  have hz : BoxSmooth b.side (0 : Torus b.N → ℝ) := BoxSmooth.const _ _
  have hm := (h.bottom.plainFloor hl).kernel hz hl (form b.side f) zero_lt_one
  simp only [sub_self,zero_add,mul_one] at hm
  filter_upwards [hm,h.eigen.layer_error hf hl (half_pos he),self_mem_nhdsWithin]
    with t hb ht hp
  have hp' : 0 < t := hp
  have hc := ht (jointStep b (form b.side f) t F)
    ⟨_,jointMove_pair b.side_pos hp' hf.lp,EventuallyEq.rfl⟩
  filter_upwards [cap_rows hl (form b.side f) hp' (hz.cont b.side_pos)
    (show 0 < t*ε/4 by positivity)] with ρ hr
  filter_upwards [hr] with m hd u hu hx
  have hh := hb.defect (by positivity) hd hu hf.lp
  rw [twistedStep_op,neg_zero,zero_weight,zero_weight] at hh
  rw [le_div_iff₀ (by positivity)] at hx
  change rms (matAvg (gridStep b (form b.side f) t ρ m) u - u) ≤ _ at hh
  linarith only [hh,hx,hc]

theorem Ground.last_defect (h : Ground b f) (hf : RealWave F f) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop, ∀ u : Sites b.N m → ℝ,
      rms u = 1 → waveSize (meshLift u-F) ≤ ε/(4*(exp 1 + 1)) →
        rms (matAvg (gridFree b.side s m) u - u) ≤ ε := by
  have hz : BoxSmooth b.side (0 : Torus b.N → ℝ) := BoxSmooth.const _ _
  filter_upwards [hz.fixed_heat b.side_pos zero_lt_one,h.free_error hf (half_pos he),
    self_mem_nhdsWithin] with t hb ht hp
  filter_upwards [continuous_rows (twistedHeat_cont b.side_pos hp (hz.cont b.side_pos))
    (show 0 < ε/4 by positivity)] with m hd u hu hx
  have hh := hb.defect (by positivity) hd hu hf.lp
  rw [twistedHeat_op,neg_zero,zero_weight,zero_weight] at hh
  rw [le_div_iff₀ (by positivity)] at hx
  change rms (matAvg (gridFree b.side t m) u - u) ≤ _ at hh
  linarith only [hh,hx,ht]

theorem Ground.fine_fit (h : Ground b f) {A : Torus b.N → ℝ}
    (hf : RealWave (liftR A) f) (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ+ in atTop,
      ∃ u : Sites b.N m → ℝ, GroundMesh b (form b.side f) s ρ m u ε ∧
        waveSize (meshLift u - liftR A) ≤ δ := by
  have hz : BoxSmooth b.side (0 : Torus b.N → ℝ) := BoxSmooth.const _ _
  have hm := (h.bottom.plainFloor hl).finite_step hz hl (form b.side f) zero_lt_one
  simp only [sub_self,zero_add,mul_one] at hm
  filter_upwards [hm,h.step_defect hf hl he,h.last_defect hf he,
    hz.finite_free b.side_pos zero_lt_one,self_mem_nhdsWithin] with t hb hc ht he' hp
  have hp' : 0 < t := hp
  filter_upwards [hb,hc] with ρ hr hc' δ hd
  have hh : 0 < min δ (min (t*ε/(4*(exp t+1))) (ε/(4*(exp 1+1)))) := by positivity
  filter_upwards [hr,hc',ht,he',h.unit_endpoint hf ha hh] with m hm₁ hm₂ hm₃ hm₄ hmu
  obtain ⟨u,hu,hv,hx⟩ := hmu
  simp only [le_min_iff] at hx
  exact ⟨u,⟨hu,hv,hm₁,hm₄,hm₂ u hv hx.2.1,hm₃ u hv hx.2.2⟩,hx.1⟩

theorem Ground.finite_approximation (h : Ground b f) {A : Torus b.N → ℝ}
    (hf : RealWave (liftR A) f) (ha : ∀ X, 0 ≤ A X) (hl : 1 < b.side/2)
    (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ m : ℕ+ in atTop,
      ∃ u : Sites b.N m → ℝ, GroundMesh b (form b.side f) s ρ m u ε ∧
        waveSize (meshLift u - liftR A) ≤ δ := by
  filter_upwards [h.fine_fit hf ha hl he] with s hs
  filter_upwards [hs] with ρ hr
  exact hr δ hd

end CoulombBEC
