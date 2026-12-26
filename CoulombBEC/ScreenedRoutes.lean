module

public import CoulombBEC.TerminalExpense
public import CoulombBEC.RejectedTransfer

/-!
# Uniform estimates for all finitely many draws of the reference lanes
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ E : ℝ} {j : PathGrid b τ} {F : FieldFn b.N}

open Sway

variable {n m k : ℕ} [NeZero n] [NeZero m] {g : Gate} {K : ℝ} {f : Amp b.N}

def refuse (g : Gate) (d : ℝ) := 6 * exp (-(g.rate*d/4))

theorem refuse_nn (g : Gate) (d : ℝ) : 0 ≤ refuse g d := by unfold refuse; positivity

omit [NeZero m] in
theorem reject_cost (L : Lane n m) (h : Ground b f) (hf : RealWave F f)
    (hg : g.Calibrated b τ n) :
    ∀ᶠ j in refinements b τ (form b.side f) F,
      rms (j.transported (form b.side f) (fun p ↦ flag (L.reject g j p))) ≤
        refuse g b.density := by
  have hh := L.rejection h hf hg.side hg.density hg.area hg.grid.floor hg.time hg.duration hg.risk
  let δ := 3*exp (-(g.rate*b.density/4))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hh,transport_bound (K:=1) hg.time hg.short hd] with j hj hw
  rw [show refuse g b.density = 2*δ by unfold δ refuse; ring]
  apply hw _ (fun _ ↦ flag_nn _) (fun _ ↦ flag_le _)
  have he (p : j.Path) : flag (L.reject g j p) ^ 2 = flag (L.reject g j p) := by
    by_cases hp : L.reject g j p <;> simp [hp]
  simp only [he]
  refine hj.trans ?_
  rw [show δ^2 = 9 * exp (-(g.rate*b.density/2)) by
    unfold δ
    rw [mul_pow,sq (exp _),← exp_add,
      show -(g.rate*b.density/4) + -(g.rate*b.density/4) = -(g.rate*b.density/2) by ring]
    norm_num]
  exact mul_le_mul_of_nonneg_right (by norm_num) (exp_pos _).le

structure Screened (j : PathGrid b τ) (E : ℝ) (g : Gate) (K : ℝ)
    {n m k : ℕ} [NeZero n] [NeZero m] (P : Frame n m k) : Prop
    extends j.Usable E g K n where
  highDensity : 16*g.growth τ / Sway.charge ≤ b.density
  refused : ∀ p, rms (j.transported E (fun y ↦ flag ((P.lane p).reject g j y))) ≤ refuse g b.density
  weighed : ∀ (U : g.Grid b n) (p q : Pick m k) (same : Prop),
    let C : Corridor g b n m := P.beside U (P.lane p) q
    rms (j.transported E (C.overrun same)) ≤ 2*C.residual τ same

end PathGrid

namespace PathGrid

open Sway

variable {b : Box} {τ K : ℝ} {F : FieldFn b.N} {n m k : ℕ} [NeZero n] [NeZero m]
    {g : Gate} {f : Amp b.N}

theorem screened (h : Ground b f) (hf : RealWave F f) (hg : g.Calibrated b τ n)
    (hK : 1 ≤ K) (hk : coverScale g ≤ K) (hd : 16*g.growth τ / Sway.charge ≤ b.density)
    (P : Frame n m k) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.Screened (form b.side f) g K P := by
  have ha := eventually_all.mpr fun p ↦ reject_cost (P.lane p) h hf hg
  have hb := eventually_all.mpr fun p ↦ eventually_all.mpr fun q ↦
    transported_pair h hf hg (P.beside hg.grid (P.lane p) q)
  filter_upwards [usable h hf hg hK hk,ha,hb] with j hj hx hy
  exact ⟨hj,hd,hx,fun _ ↦ hy⟩

end PathGrid

end CoulombBEC
