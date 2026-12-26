module

public import CoulombBEC.AccumulatedFees

/-!
# Uniform exponential integrability on any set of cells with distinct longitudinal coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {g : Gate} {n m : ℕ} [NeZero n] {τ E : ℝ} {j : PathGrid b τ}
    {f : Amp b.N} {F : FieldFn b.N}

namespace Gate

def momentRate (g : Gate) (τ : ℝ) := 320*g.pathRate τ
def momentCost (g : Gate) (τ : ℝ) :=
  g.momentRate τ + (temporalFee g.p g.t 50 (g.momentRate τ) + 2)

theorem momentRate_pos (g : Gate) (τ : ℝ) : 0 < g.momentRate τ := by
  have := g.pathRate_ge τ
  unfold momentRate
  positivity

theorem momentCost_ge (g : Gate) (τ : ℝ) : 1 ≤ g.momentCost τ := by
  rw [momentCost]
  linarith only [g.momentRate_pos τ,temporalFee_pos g.p g.t 50 (g.momentRate_pos τ).le]

end Gate

def PathGrid.CellMoments (j : PathGrid b τ) (E : ℝ) (g : Gate) (n : ℕ) [NeZero n] :=
  ∀ S : Finset (Cell n), S.Nonempty → Set.InjOn (fun a : Cell n ↦ a 0) ↑S →
    j.average E (fun p ↦ exp (320 * ∑ a ∈ S, j.loadAt g p (meshSite a))) ≤
      exp (g.momentCost τ * S.card)

theorem Ground.cell_moments (h : Ground b f) (hf : RealWave F f)
    (hg : g.Grid b n) (hl : 40 < b.side/2) (hd : 1 ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : 2*g.momentRate τ ≤ b.density) :
    ∀ᶠ j in refinements b τ (form b.side f) F, j.CellMoments (form b.side f) g n := by
  unfold PathGrid.CellMoments
  refine eventually_all.mpr fun S ↦ eventually_all.mpr fun hn ↦ eventually_all.mpr fun hi ↦ ?_
  let _ : Nonempty (↥S) := hn.to_subtype
  let z := fun a : ↥S ↦ meshSite (a.val)
  have he : CellChart (fun a : ↥S ↦ a.val) (fun _ ↦ false) :=
    fun a c e ↦ Subtype.ext (hi a.property c.property (congrArg (fun y ↦ y.2.1) e))
  have hz : ApartSites b.side z := by
    intro a c hac
    have hh := hg.apart (show a.val ≠ c.val from fun e ↦ hac (Subtype.ext e))
    unfold z
    linarith only [hh,g.radius_floor]
  have ha : AreaCount b.side 50 z := he.area b.side_pos hg.one le_rfl
  filter_upwards [h.field_time hf g.p hl hd hz ha g.net (g.momentRate_pos τ).le hu hτ ht]
    with j hj
  have hh := hj j.slice (j.slice_nn hτ) (j.slice_total hτ ht)
  rw [Fintype.card_coe] at hh
  have heq (p : j.Path) : 320 * (∑ a ∈ S, j.loadAt g p (meshSite a)) =
      g.momentRate τ * S.card + g.momentRate τ * ∑ a : ↥S, j.travelLoad g.t (z a) j.slice p := by
    simp only [PathGrid.loadAt,PathGrid.burden,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,
      mul_one,Gate.momentRate,z]
    rw [← sum_attach S (fun a ↦ j.travelLoad g.t (meshSite a) j.slice p),
      show S.attach = (univ : Finset (↥S)) from rfl]
    ring
  simp only [heq,exp_add]
  rw [PathGrid.avg_scale,Gate.momentCost,add_mul,exp_add]
  exact mul_le_mul_of_nonneg_left hh (exp_pos _).le

def PathGrid.ProbedCells (j : PathGrid b τ) (E : j.Tilt) (g : Gate) (n : ℕ) [NeZero n] :=
  ∀ S : Finset (Cell n), S.Nonempty → Set.InjOn (fun a : Cell n ↦ a 0) ↑S →
    j.survey E (fun p ↦ exp (160 * ∑ a ∈ S, j.loadAt g p (meshSite a))) ≤
      exp (g.momentCost τ * S.card)

theorem PathGrid.Soft.probe {D : j.Tilt} (h : j.Soft D) (hc : j.CellMoments D.orig g n) :
    j.ProbedCells D g n := by
  intro S hn hi
  apply h.ceiling
  · linarith only [one_le_mul_of_one_le_of_one_le (g.momentCost_ge τ)
      (show 1 ≤ (S.card:ℝ) by exact_mod_cast hn.card_pos),add_one_le_exp (g.momentCost τ*S.card)]
  simp only [sq,← exp_add,← add_mul,show (160:ℝ)+160=320 by norm_num]
  exact hc S hn hi

end CoulombBEC
