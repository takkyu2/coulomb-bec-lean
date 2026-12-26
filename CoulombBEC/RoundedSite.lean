module

public import CoulombBEC.RoundedEvents
public import CoulombBEC.UsableSite

/-!
# Spatial slack at the terminal time and a simultaneous estimate for unready centers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {Q : Type} [Fintype Q] {b : Box} {τ E L R c M : ℝ} {z : Q → Site}
    {f : Amp b.N} {F : FieldFn b.N} {p : Pricing} {t w : Finset Space}

theorem rounded_hits (b : Box) (R : ℝ) (x : Site) :
    ∀ᶠ m : ℕ+ in atTop, ∀ X, localHits b R x X ≤
      localHits b (R+1) x (meshConfig (meshLabels m.val X)) := by
  have hh := eventually_all.mpr fun i : Fin b.N ↦ configuration_scalar (b:=b)
    ((siteRadius_cont b.side).comp ((continuous_site i).sub (continuous_const (y:=x)))) zero_lt_one
  filter_upwards [hh] with m hm X
  apply sum_le_sum
  intro i _
  by_cases hi : siteRadius b.side (site X i - x) ≤ R
  · have hj := (le_abs_self _).trans (hm i X)
    simp only [Function.comp_apply,Pi.sub_apply] at hj
    have hv : siteRadius b.side (site (meshConfig (meshLabels m.val X)) i - x) ≤ R+1 := by
      linarith only [hi,hj]
    simp only [reached,ite_eq_left hi,ite_eq_left hv,le_refl]
  · rw [show reached b.side R (site X i-x) = 0 by simp [reached,hi]]
    exact reached_nn ..

theorem rounded_ready (hl : 1 < b.side/2) (x : Site) (t : Finset Space) :
    ∀ᶠ m : ℕ+ in atTop, ∀ X, ReadySite b R c M t x X →
      ReadySite b (R+1) c (M+1) t x (meshConfig (meshLabels m.val X)) := by
  have hv := (eventually_all_finset t).mpr fun v _ ↦
    configuration_scalar (b:=b) (fieldIncrement_cont hl x v).abs zero_lt_one
  filter_upwards [rounded_hits b R x,configuration_scalar (b:=b)
    (localDensity_cont b x) zero_lt_one,hv] with m hm hd hh X hx
  refine ⟨hx.1.trans (hm X),?_,fun v hvt ↦ ?_⟩
  · linarith only [hx.2.1,(le_abs_self _).trans (hd X)]
  · linarith only [hx.2.2 v hvt,(le_abs_self _).trans (hh v hvt X)]

def siteRate (p : Pricing) (R : ℝ) (w t : Finset Space) :=
  witnessRate (Fintype.card (Alert w t)) (fixedRate p R w)

theorem siteRate_pos (p : Pricing) (hr : 0 < R) (hw : ProbeCover R w) (t : Finset Space) :
    0 < siteRate p R w t := witnessRate_pos Fintype.card_pos (fixedRate_pos hr hw p)

theorem Ground.grid_unready [Nonempty Q] (h : Ground b f) (hF : RealWave F f)
    (hp : OuterScale p R) (hl : 3*(R+1) < b.side/2) (hd : 1 ≤ b.density)
    (hz : WideSites b.side R z) (hw : ProbeCover R w) (hn : ProbeNet t)
    (ha : AreaCount b.side L z)
    (hd' : witnessScale (Fintype.card (Alert w t)) (fixedRate p R w) ≤ b.density)
    (hτ : 0 < τ) (ht : τ ≤ 1) :
    ∀ᶠ j in refinements b τ E F, j.chance E (fun y ↦ ∀ q,
      ¬ReadySite b (R+1) (deficitRate p R) (readyLevel p R L w+1) t (z q)
        (meshConfig (j.finish y))) ≤
      exp (-(siteRate p R w t / 2 * b.density * Fintype.card Q)) := by
  have hl' : 1 < b.side/2 := by linarith only [hp.size,hl]
  have hb := eventually_all.mpr fun q ↦ rounded_ready (R:=R) (c:=deficitRate p R)
    (M:=readyLevel p R L w) hl' (z q) t
  have hs := siteRate_pos p (by linarith only [hp.size] : 0 < R) hw t
  have h₀ : 0 < siteRate p R w t*b.density*(Fintype.card Q:ℝ) :=
    mul_pos (mul_pos hs b.density_pos) (by positivity)
  have he : Tendsto (fun j ↦ exp (-(siteRate p R w t*b.density*Fintype.card Q)) + 123*j.err)
      (refinements b τ E F) (𝓝 (exp (-(siteRate p R w t*b.density*Fintype.card Q)))) := by
    simpa using (((grid_error b τ E F).const_mul 123).const_add
      (exp (-(siteRate p R w t*b.density*Fintype.card Q))))
  have hb' := he.eventually_le_const (u:=exp (-(siteRate p R w t / 2 * b.density * Fintype.card Q)))
    (exp_lt_exp.mpr (by linarith only [h₀]))
  filter_upwards [hb',grid_ready b τ E F,grid_near hF.lp (hF.mass_eq.trans h.2.2.1),
    (grid_space b τ E F).eventually hb] with j hk hj hu hm
  refine le_trans ?_ hk
  let P := fun x : j.Point ↦ ∀ q, ¬ReadySite b (R+1) (deficitRate p R)
    (readyLevel p R L w+1) t (z q) (meshConfig x)
  refine (hj.1.end_event hF hu hτ ht P).trans (add_le_add ?_ le_rfl)
  exact h.unready_sites hF hp hl hd hz hw hn ha hd' (fun X hx q hr ↦ hx q (hm q X hr))

end CoulombBEC
