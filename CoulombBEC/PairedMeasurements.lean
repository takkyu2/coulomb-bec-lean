module

public import CoulombBEC.DualEnsemble
public import CoulombBEC.DetourSum

/-!
# Simultaneous finite-lane estimates on refinements of an actual ground state
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {g : Gate} {n m : ℕ} [NeZero n] {τ E : ℝ} {j : PathGrid b τ}
    {f : Amp b.N} {F : FieldFn b.N}

structure Gate.Calibrated (g : Gate) (b : Box) (τ : ℝ) (n : ℕ) [NeZero n] : Prop where
  grid : g.Grid b n
  large : 8 ≤ n
  time : 0 < τ
  duration : τ ≤ g.horizon
  tube : τ ≤ tubeTime
  margin : g.a ≤ g.count/4
  area : 50 ≤ g.L
  width : 3*g.tube < b.side/2
  supply : 16 ≤ g.count*b.density
  risk : 16 ≤ g.rate*b.density
  density : g.density ≤ b.density
  funds : g.Funded b τ

namespace Gate.Calibrated

variable (h : g.Calibrated b τ n)

include h

theorem short : τ ≤ 1 := h.duration.trans (min_le_left ..)
theorem side : 3*g.radius < b.side/2 := by
  have he := h.width
  unfold Gate.tube Gate.pitch at he
  linarith only [he,g.radius_pos]
theorem length : 40 < b.side/2 := by linarith only [h.side,g.radius_floor]
theorem usable : g.Scale b :=
  ⟨by linarith only [h.length],h.funds.large,h.margin,h.supply⟩

end Gate.Calibrated

structure PathGrid.Qualified (j : PathGrid b τ) (E : ℝ) (g : Gate) (n : ℕ) [NeZero n] : Prop where
  scale : g.Calibrated b τ n
  light : j.Light E
  prepared : j.Prepared g.t g.tube g.tube (movementPrice g.tube g.pairLevel)
  cells : j.CellMoments E g n

theorem Ground.qualified (h : Ground b f) (hf : RealWave F f)
    (hg : g.Calibrated b τ n) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.Qualified (form b.side f) g n := by
  have hw : g.tube/8 ≤ g.tube := by linarith only [g.tube_large]
  let e := form b.side f
  filter_upwards [grid_ready b τ e F,(grid_total b e F hg.time hg.short).eventually_le_const one_lt_two,
    grid_prepared e F hg.time hg.short hg.tube g.tube_large hg.width hg.funds.large g.net
      g.tube_large hw (movementPrice g.tube g.pairLevel),
    h.cell_moments hf hg.grid hg.length hg.funds.large hg.time hg.short hg.funds.fields]
      with j hj hm hp hc
  exact ⟨hg,⟨hj.1.1,hg.time,by simpa only [PathGrid.average,mul_one] using hm⟩,hp,hc⟩

def Corridor.residual (C : Corridor g b n m) (τ : ℝ) (same : Prop) :=
  g.prefactor τ * (flag same + 3*C.sizeExpense τ) * exp (2*C.sizeExpense τ)

theorem Ground.measured_test [NeZero m] (h : Ground b f) (hf : RealWave F f)
    (hg : g.Calibrated b τ n) (C : Corridor g b n m) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ same : Prop,
      ∀ D : j.Tilt, D.orig = form b.side f → j.survey D (C.overrun same) ≤ C.residual τ same := by
  have hs : C.screen.Sparse b g :=
    Lane.sparse (sides C.one C.two) hg.area hg.grid.floor
  filter_upwards [h.qualified hf hg,hs.rare h hf hg.side hg.density hg.time hg.duration]
    with j hj hr same D he
  have hu : j.Soft D := ⟨he.symm ▸ hj.light⟩
  exact C.overrun_bound hu (hu.probe (he.symm ▸ hj.cells)) (he.symm ▸ hr) hg.funds same

theorem Ground.measured_pair [NeZero m] (h : Ground b f) (hf : RealWave F f)
    (hg : g.Calibrated b τ n) (C : Corridor g b n m) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ same : Prop,
      j.average (form b.side f) (C.overrun same) ≤ C.residual τ same := by
  filter_upwards [h.qualified hf hg,h.measured_test hf hg C] with j hj hh same
  rw [← hj.light.plain_eq]
  exact hh same _ rfl

theorem Ground.overrun_square [NeZero m] (h : Ground b f) (hf : RealWave F f)
    (hg : g.Calibrated b τ n) (C : Corridor g b n m) :
    ∀ᶠ j in refinements b τ (form b.side f) F, ∀ same : Prop,
      j.average (form b.side f) (fun p ↦ C.overrun same p ^ 2) ≤ (C.residual τ same)^2 := by
  filter_upwards [h.measured_test hf hg C] with j hh same
  exact PathGrid.Light.dual_square (C.overrun_nn same hg.time) (hh same)

end CoulombBEC
