module

public import CoulombBEC.ConditionalTransfer

/-!
# Tube indicator products and untouched labels under a partial refresh
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ : ℝ} {j : PathGrid b τ} {I J U : Finset (Fin b.N)}
    {B : Fin b.N → ℝ} {x : j.Tracks}

theorem bundle_eq (j : PathGrid b τ) (I : Finset (Fin b.N)) (B : Fin b.N → ℝ) (x : j.Tracks) :
    j.bundle I B x = flag (∀ i ∈ I, j.activeTrack (B i) (x i)) := by
  by_cases h : ∀ i ∈ I, j.activeTrack (B i) (x i)
  · rw [flag_yes h]
    exact prod_eq_one fun i hi ↦ flag_yes (h i hi)
  rw [flag_no h]
  push Not at h
  obtain ⟨i,hi,hh⟩ := h
  exact prod_eq_zero hi (flag_no hh)

theorem bundle_union (j : PathGrid b τ) (I J : Finset (Fin b.N)) (B : Fin b.N → ℝ)
    (x : j.Tracks) :
    j.bundle (I ∪ J) B x = j.bundle I B x * j.bundle J B x := by
  rw [bundle_eq,bundle_eq,bundle_eq,forall_mem_union]
  simp only [flag]
  split_ifs <;> simp_all

theorem bundle_support (hx : j.bundle I B x ≠ 0) : ∀ i ∈ I, j.activeTrack (B i) (x i) := by
  rw [bundle_eq] at hx
  exact of_not_not (fun hh ↦ hx (flag_no hh))

theorem Layout.refresh {D P : j.Layout} {L : Finset (Fin b.N)}
    (hx : j.bundle U D.radius x ≠ 0) (hl : L ⊆ U)
    (hp : ∀ i ∈ U, i ∉ L → P.radius i = D.radius i) (e : ℝ) (y : j.Tracks) :
    P.withPins e U (patch L x y) = P.withPins e L (patch L x y) := by
  rw [withPins,withPins,bundle_eq,bundle_eq]
  have he : (∀ i ∈ U, j.activeTrack (P.radius i) (patch L x y i)) ↔
      ∀ i ∈ L, j.activeTrack (P.radius i) (patch L x y i) := by
    refine ⟨fun h i hi ↦ h i (hl hi),fun h i hi ↦ ?_⟩
    by_cases ha : i ∈ L
    · exact h i ha
    rw [hp _ hi ha,patch_out ha]
    exact bundle_support hx i hi
  rw [he]

theorem Layout.refresh_law {D P : j.Layout} {L : Finset (Fin b.N)}
    (hx : j.bundle U D.radius x ≠ 0) (hl : L ⊆ U)
    (hp : ∀ i ∈ U, i ∉ L → P.radius i = D.radius i) (e : ℝ) (W : j.Tracks → ℝ) :
    insertLaw L (P.withPins e U) (D.withPins e U) x W =
      insertLaw L (P.withPins e L) (D.withPins e L) x W := by
  simp only [insertLaw,redraw,Layout.refresh hx hl hp,
    Layout.refresh (P:=D) hx hl (fun _ _ _ ↦ rfl)]

end PathGrid

end CoulombBEC
