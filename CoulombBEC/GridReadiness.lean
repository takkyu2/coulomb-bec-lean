module

public import CoulombBEC.ReversePins

/-!
# Preparing one grid simultaneously for every transfer with two prescribed radii
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ T K B : ℝ} {t : Finset Space}

def transferRate (B T K τ : ℝ) := max (bridgeAllowance B T K τ) (bridgeAllowance 1 T K τ)

theorem transferRate_one (B T K τ : ℝ) : 1 ≤ transferRate B T K τ :=
  (bridgeAllowance_one ..).trans (le_max_left _ _)

structure PathGrid.Prepared (j : PathGrid b τ) (t : Finset Space) (B T K : ℝ) : Prop where
  scale : j.Scale t T (scaleBound b t (transferRate B T K τ)) (transferRate B T K τ)
  narrow : j.Sized 1
  wide : j.Sized B
  large : 1 ≤ B
  size : B/8 ≤ T

theorem grid_prepared (e : ℝ) (F : FieldFn b.N) (hτ : 0 < τ) (hu : τ ≤ 1)
    (hshort : τ ≤ tubeTime) (ht : 1 ≤ T) (hl : 3*T < b.side/2) (hd : 1 ≤ b.density)
    (hn : ProbeNet t) (hb : 1 ≤ B) (hw : B/8 ≤ T) (K : ℝ) :
    ∀ᶠ j in refinements b τ e F, j.Prepared t B T K := by
  have hs : 1 < b.side/2 := by linarith
  filter_upwards [grid_sized b τ e F zero_lt_one,grid_sized b τ e F (zero_lt_one.trans_le hb),
    grid_fine b e F hs hτ (PathGrid.scaleBound b t (transferRate B T K τ)),
    grid_ready b τ e F,(grid_cap b τ e F).eventually
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))] with j h₁ h₂ hf hr hc
  exact ⟨⟨⟨hτ,hu,hs,ht,hr.1.2.2.2,le_of_lt hc⟩,hshort,hl,hd,hn,hf,
    zero_le_one.trans (transferRate_one ..),le_rfl⟩,h₁,h₂,hb,hw⟩

namespace PathGrid.Prepared

variable {j : PathGrid b τ} {L : j.Layout} {E : j.Exterior} {r : j.Path}
    {S : Finset (Fin b.N)} {w : j.Tracks}

theorem localize (h : j.Prepared t B T K) (hs : S ⊆ E.labels)
    (hB : ∀ i, L.radius i = 1 ∨ L.radius i = B)
    (he : j.Shares E.labels r E.path)
    (hr : ∀ i ∈ S, L.reachable i)
    (ho : ∀ i ∈ S, j.Covers (L.terminal i) (L.origin i) B T)
    (hm : ∀ i ∈ S, j.Managed t E.labels r E.base (L.origin i) K) :
    Localized E L S t T K (scaleBound b t (transferRate B T K τ)) (transferRate B T K τ) r := by
  have hu (i) : L.radius i ≤ B := (hB i).elim (fun e ↦ e.trans_le h.large) Eq.le
  refine ⟨h.scale,fun i _ ↦ (div_le_div_of_nonneg_right (hu i) (by norm_num)).trans h.size,
    hs,he,fun i _ ↦ ?_,fun i _ ↦ ?_,fun i hi ↦ ?_,hr,hm⟩
  · rcases hB i with hx|hx
    · rw [hx]; exact h.narrow
    rw [hx]; exact h.wide
  · rcases hB i with hx|hx
    · rw [hx]; exact le_max_right _ _
    rw [hx]; exact le_max_left _ _
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right (hu i) (by norm_num))) (ho i hi)

end PathGrid.Prepared

end CoulombBEC
