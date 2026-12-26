module

public import CoulombBEC.SheetHeight

/-!
# Uniform population and normalization bounds at both smoothing radii
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators

namespace Fluct

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {N : ℕ}
    {U : Site → ℂ} {u : Site → ℝ}

open Sway

variable {k n m : ℕ} [NeZero n] {g : Gate} {R K : ℝ} {a : Sway.Square k → Cell n}

variable {τ E δ : ℝ} {j : PathGrid b τ}

def panelWeight (j : PathGrid b τ) (R : ℝ) (a : Sway.Square k → Cell n) :=
  normalized j.m (profile b R a)

structure Fits (j : PathGrid b τ) (E δ R : ℝ) (a : Sway.Square k → Cell n) : Prop where
  weight : Weight b.side (profile b R a) spectral (cap b k peak)
  low : 1/2 ≤ normalizer j.m (profile b R a)
  high : normalizer j.m (profile b R a) ≤ 2
  variance : Turn.variation (panelWeight j R a) (j.arrival E) ≤ 3*δ/b.density

theorem cap_ratio (b : Box) (k : ℕ) (K : ℝ) :
    cap b k K / b.volume = K/area k := by
  unfold cap
  have := b.vol_pos
  field_simp

theorem cap_count (b : Box) (k : ℕ) (K : ℝ) :
    cap b k K / b.N = (K/area k)/b.density := by
  simp only [cap,Box.density,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem fit (hg : Ground b ψ) (hf : RealWave F ψ)
    (hw : Weight b.side (profile b R a) spectral (cap b k peak))
    (hτ : 0 < τ) (ht : τ ≤ 1) (hδ : 0 < δ)
    (hk : densityCap/area k ≤ δ) (he : spectral * chargeError b ψ ≤ δ) :
    ∀ᶠ j in refinements b τ E F, Fits j E δ R a := by
  filter_upwards [hw.mean,hw.variance_grid hg hf hτ ht hδ] with j hj hv
  refine ⟨hw,hj.1,hj.2,hv.trans (div_le_div_of_nonneg_right ?_ b.density_pos.le)⟩
  rw [cap_ratio]
  have hp : peak ≤ densityCap := by unfold densityCap; linarith only [peak_pos]
  linarith only [he,(div_le_div_of_nonneg_right hp (area_pos k).le).trans hk]

def Paired (j : PathGrid b τ) (E δ : ℝ) (a : Sway.Square k → Cell n) :=
  Fits j E δ 1 a ∧ Fits j E δ 2 a

theorem paired (hg : Ground b ψ) (hf : RealWave F ψ) (hl : 2 < b.side/2)
    (hd : g.Grid b n) (hi : Function.Injective a)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hδ : 0 < δ)
    (hk : densityCap/area k ≤ δ) (he : spectral * chargeError b ψ ≤ δ) :
    ∀ᶠ j in refinements b τ E F, Paired j E δ a :=
  (fit hg hf (profile_weight hd hi le_rfl (by linarith only [g.radius_floor])
    (by linarith) peak_one) hτ ht hδ hk he).and
    (fit hg hf (profile_weight hd hi one_le_two (by linarith only [g.radius_floor])
      hl peak_two) hτ ht hδ hk he)

end Fluct

end CoulombBEC
