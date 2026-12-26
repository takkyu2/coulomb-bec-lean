module

public import CoulombBEC.ShiftedSheet
public import CoulombBEC.MotionReturn

/-!
# One grid and one initial probability weight for every detecting displacement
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

variable {η : ℝ} {A : Torus b.N → ℝ}

structure Complete (j : PathGrid b τ) (E η W : ℝ) (F : FieldFn b.N)
    (n : ℕ) (u : j.Vertex → ℝ) : Prop where
  valid : j.Valid E
  close : waveSize (meshLift (j.arrival E) - F)^2 ≤ η/b.density
  nn : ∀ x, 0 ≤ u x
  mass : (𝔼 x,u x) = 1
  support : ∀ x, u x ≠ 0 → siteRadius b.side (meshSite x) ≤ W
  all : ∀ (i : Fin 3) (r : ℕ), r ≤ n/24 → Detect j E η u (slabOffset n i r)

theorem common_grid (hg : Ground b ψ) (hf : RealWave (liftR A) ψ) (ha : ∀ X, 0 ≤ A X)
    (ht : Tuned g τ δ η k) (hs : Sufficient b g τ η n k)
    (he : spectral * chargeError b ψ ≤ δ)
    (hw : ∀ᶠ j in refinements b τ (form b.side ψ) (liftR A),
      Walk.Local j (form b.side ψ) (2*reach g k) threshold δ δ)
    (hn : 96 ≤ n) (hk : 24*width k ≤ n) :
    ∃ j : PathGrid b τ, Complete j (form b.side ψ) η (widthLimit g k)
      (liftR A) n (window j n k) := by
  obtain ⟨m,P,_⟩ := frame_exists (k:=k) hn hk 0 (Nat.zero_le _)
  have c := hs.calibrated
  have hu := paired (E:=form b.side ψ) hg hf (by linarith only [c.length])
    c.grid P.origin_injective ht.time c.short ht.narrow.pos ht.narrow.height he
  have hall := eventually_all.mpr fun i ↦ eventually_all.mpr fun r : Fin (n/24+1) ↦
    detect hg hf ht hs he hw hn hk i r.val (Nat.le_of_lt_succ r.isLt)
  have hv := (Walk.landing_limit (E:=form b.side ψ) hf.lp ht.time c.short).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hv
  have hx := hv.eventually_le_const (div_pos ht.pos b.density_pos)
  obtain ⟨j,hd,hu,hj,hx,hq⟩ := hg.mesh_multiple hf ha (by linarith only [c.length]) ht.time
    (hu.and ((grid_ready b τ _ _).and (hx.and hall))) n
  refine ⟨j,hj.1.1,hx,hu.1.nn,hu.1.mass,?_,fun i r hr ↦ hq i ⟨r,Nat.lt_succ_of_le hr⟩ hd⟩
  intro x h
  have hh := origin_within P c.grid (meshSite x) (weight_live h)
  rw [sub_zero] at hh
  exact hh.trans (widthLimit_reach _ _)

end Fluct

end CoulombBEC
