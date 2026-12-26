module

public import CoulombBEC.TubeMass
public import CoulombBEC.ShortExcursion
public import CoulombBEC.LongHits

/-!
# Realization of the short-track test and the enclosing tube in relative coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {ℓ B : ℝ} {T D : ℕ} {m : ℕ+} {b : Box} {τ E : ℝ} {F : FieldFn b.N}

theorem inTube.scale {h : T = 2^D} {x : Fin T → Cell m.val}
    (hx : inTube ℓ B h x) (hb : 0 < B) :
    ShortTrip (ℓ/B) h (fun k ↦ meshSite (originTrack x k)) := by
  intro e
  have hh := hx e
  rw [map_sub,mul_comm B,← div_le_iff₀ hb,siteRadius,mul_div_right_comm] at hh
  exact hh

theorem inTube.stay {h : T = 2^D} {x : Fin T → Cell m.val}
    (hx : inTube ℓ B h x) (hb : 0 < B) (hl : 0 < ℓ) (k : Fin (T+1)) :
    siteRadius ℓ (meshSite (originTrack x k)) ≤ B/8 := by
  have hh := (hx.scale hb).stays (div_pos hl hb) k
  have h₁ : originTrack x (Fin.last T) = 0 := by simp [originTrack]
  rw [h₁,map_zero,sub_zero,siteRadius,← mul_div_right_comm,div_le_iff₀ hb] at hh
  unfold siteRadius
  linarith only [hh]

theorem resolve_grid (b : Box) (E : ℝ) (F : FieldFn b.N) (hτ : 0 < τ) :
    ∀ᶠ j in refinements b τ E F, Resolved b.side j.s j.m (j.n+1) := by
  apply in_refinements.mpr
  exact Eventually.of_forall fun ε ↦ Eventually.of_forall fun D ↦
    Eventually.of_forall fun ρ ↦ (resolve_time b.side_pos
      (show 0 < clockStep τ D by unfold clockStep; positivity)
      (clockInterior D + 1)).mono fun m hm _ _ _ ↦ hm

theorem PathGrid.short_iff (j : PathGrid b τ) (x : Fin b.N → Fin (j.n+1) → Cell j.m.val)
    (z : j.Point) (i : Fin b.N) :
    j.short (bringHome z x) i ↔ inTube b.side 1 j.dyadic (x i) := by
  simp only [short,ShortTrip,inTube,oneTrack,home_eq,map_add,map_sub,add_sub_add_right_eq_sub,
    one_mul]

end CoulombBEC
