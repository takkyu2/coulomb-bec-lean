module

public import CoulombBEC.WindowAdd
public import CoulombBEC.CenterKernel

/-!
# Physical volume bound for a tube on sufficiently fine spatial grids
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open scoped BigOperators
open Real

variable {b : Box} {τ E B C : ℝ} {F : FieldFn b.N}
  {j : PathGrid b τ}

def tubeVolume (B : ℝ) := 1 + volumeShell * B^3
def windowFactor (B : ℝ) := 1 + √(tubeVolume B)

def PathGrid.Sized (j : PathGrid b τ) (B : ℝ) : Prop :=
  SpatialBound b.side (windowFactor B) (fun a : j.Vertex ↦ ballBump b.side B (meshSite a))

theorem windowFactor_one (B : ℝ) : 1 ≤ windowFactor B :=
  le_add_of_nonneg_right (sqrt_nonneg _)

theorem windowFactor_pos (B : ℝ) : 0 < windowFactor B := zero_lt_one.trans_le (windowFactor_one B)

theorem grid_sized (b : Box) (τ E : ℝ) (F : FieldFn b.N) (hb : 0 < B) :
    ∀ᶠ j in refinements b τ E F, j.Sized B := by
  have hc : Continuous (fun z : Site × Site ↦ ballBump b.side B z.2 ^ 2) :=
    ((ballBump_cont hb _).pow 2).comp continuous_snd
  have hi := integral_mono (cont_int ((ballBump_cont hb b.side).pow 2))
    (reached_int b.side B) (ballBump_sq hb)
  have hh := (mul_le_mul_of_nonneg_left hi b.vol_pos.le).trans (reached_volume b.side_pos hb)
  filter_upwards [(grid_space b τ E F).eventually
    (site_quadrature hc (inv_pos.mpr b.vol_pos))] with j hj
  have ha := mul_le_mul_of_nonneg_left (abs_le.mp (hj 0)).2 b.vol_pos.le
  rw [mul_inv_cancel₀ b.vol_pos.ne'] at ha
  have hp : 0 ≤ tubeVolume B := by unfold tubeVolume; have := volumeShell_pos; positivity
  refine le_trans (b:=tubeVolume B) ?_ ?_
  · change b.volume * _ ≤ _
    change b.volume * (∫ x, ballBump b.side B x ^ 2) ≤ _ at hh
    dsimp only [tubeVolume]
    linarith only [ha,hh]
  · unfold windowFactor
    nlinarith only [sq_sqrt hp,sqrt_nonneg (tubeVolume B)]

theorem PathGrid.Sized.bounded (h : j.Sized B) (hb : 0 < B) (hc : 0 ≤ C)
    {G : j.Vertex → ℝ} (hg : ∀ a, siteRadius b.side (meshSite a) ≤ B/8 → |G a| ≤ C) :
    WindowNorm j B G (C*windowFactor B) := by
  have he := le_mul_of_one_le_right hc (windowFactor_one B)
  refine ⟨hc.trans he,?_,fun a ha ↦ (neg_le_neg he).trans (abs_le.mp (hg a ha)).1⟩
  have hu := SpatialBound.scale (j:=j) h C
  refine SpatialBound.dominated (j:=j) hu fun a ↦ ?_
  unfold trimPotential ballBump
  split
  next ha =>
    rw [abs_abs,cut_one hb (radius_nn b.side_pos _) (by linarith only [hb,ha]),mul_one]
    exact hg _ ha
  rw [abs_zero]
  exact mul_nonneg hc unitCore.nonneg

end CoulombBEC
