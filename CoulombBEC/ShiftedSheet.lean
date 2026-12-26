module

public import CoulombBEC.SheetSubdivision
public import CoulombBEC.SlabFrameChoice

/-!
# Exact common initial weight and all displaced terminal samples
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

variable {η : ℝ}

def window (j : PathGrid b τ) (n k : ℕ) [NeZero n] :=
  panelWeight j 1 (Frame.origin (n:=n) (k:=k))

def Detect (j : PathGrid b τ) (E η : ℝ) (u : j.Vertex → ℝ) (r : Site) : Prop :=
  ∃ s : j.Vertex, meshSite s = r ∧
    Turn.gap u (fun x ↦ u (x-s)) (j.arrival E) ≤ loss * (η/b.density)

theorem terminal_shift (P : Frame n m k) (hd : n ∣ j.m.val)
    {s : j.Vertex} (he : meshSite s = meshSite P.offset) :
    panelWeight j 1 P.terminal = (fun x ↦ window j n k (x-s)) := by
  funext x
  simp only [window,panelWeight,profile,normalized,sheet_mean hd,raw,sheet,moved,P.terminal_eq,
    map_add,map_sub,he]
  congr 1
  refine expect_congr rfl fun i _ ↦ ?_
  rw [add_comm (meshSite (Frame.origin (n:=n) i)),← sub_sub]

theorem detect (hg : Ground b ψ) (hf : RealWave F ψ)
    (ht : Tuned g τ δ η k) (hs : Sufficient b g τ η n k)
    (he : spectral * chargeError b ψ ≤ δ)
    (hw : ∀ᶠ j in refinements b τ (form b.side ψ) F,
      Walk.Local j (form b.side ψ) (2*reach g k) threshold δ δ)
    (hn : 96 ≤ n) (hk : 24*width k ≤ n) (i : Fin 3) (r : ℕ) (hr : r ≤ n/24) :
    ∀ᶠ j in refinements b τ (form b.side ψ) F, n ∣ j.m.val →
      Detect j (form b.side ψ) η (window j n k) (slabOffset n i r) := by
  obtain ⟨m,P,hp⟩ := frame_exists (k:=k) hn hk i hr
  let _ : NeZero m := ⟨by have := P.broad; have := (dims k).1; omega⟩
  filter_upwards [frame_gap hg hf ht hs he hw P] with j hj hd
  obtain ⟨s,hz⟩ := mesh_refine hd P.offset
  refine ⟨s,hz.trans hp,?_⟩
  rw [← terminal_shift P hd hz]
  exact hj hd

end Fluct

end CoulombBEC
