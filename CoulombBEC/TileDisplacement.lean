module

public import CoulombBEC.TileDraws

/-!
# Injective transverse displacements

Adapted from https://github.com/takkyu2/cubic-bose-hubbard-bec-lean
(BH/ChoicesOfPaths.lean, commit 7a1e0cbc6633c42036516b65c4211b0ca1f0aad2,
blob 39189a8a4f819821d2c433f6269b2048c65e4f12; Apache License 2.0, see LICENSE).
Modified for square inverse distance on the periodic continuum grid.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {w n i : ℕ}

abbrev Floor (n : ℕ) := Fin 2 → ZMod n
abbrev Score (w n : ℕ) := Draw w → Floor n → ℝ

def drift (n : ℕ) (Y : Draw w) (i : ℕ) : Floor n :=
  fun a => (⌊offsetAt Y i a⌋ : ℤ)
def ends (p : Tile w) := begins p + span p.1

def gain (n : ℕ) (Y : Draw w) (p : Tile w) (u : Token p) : Floor n :=
  fun a => ((u a).val:ZMod n) - ((Y p a).val:ZMod n)

theorem gain_inj (Y : Draw w) {p : Tile w} (hn : ends p ≤ n) :
    Function.Injective (gain n Y p) := by
  intro u v he
  funext a
  have he' := congrFun he a
  simp only [gain,sub_left_inj] at he'
  have h := congrArg ZMod.val he'
  have ht := (dims p.1.val).2.1
  have hu := (u a).isLt
  have hv := (v a).isLt
  unfold ends at hn
  rw [ZMod.val_natCast_of_lt (show (u a).val < n by omega),
    ZMod.val_natCast_of_lt (show (v a).val < n by omega)] at h
  exact Fin.ext h

theorem drift_zero (n : ℕ) (Y : Draw w) : drift n Y 0 = 0 := by
  ext a
  simp [drift,offset_zero]

theorem drift_early (n : ℕ) (Y : Draw w) (p : Tile w) (u : Token p) (hi : i ≤ begins p) :
    drift n (Function.update Y p u) i = drift n Y i := by
  funext a
  simp only [drift,offset_early _ _ _ hi]

theorem drift_done (n : ℕ) (Y : Draw w) (p : Tile w) (u : Token p) (hi : ends p ≤ i) :
    drift n (Function.update Y p u) i = drift n Y i + gain n Y p u := by
  funext a
  obtain ⟨x,hx⟩ := offset_done Y p hi a
  have h := hx (Y p)
  rw [Function.update_eq_self] at h
  simp only [drift,hx,h,Int.floor_add_natCast,Int.cast_add,Int.cast_natCast,Pi.add_apply,gain]
  abel

structure Local (i : ℕ) (G : Score w n) : Prop where
  early : ∀ (p : Tile w), i+1 ≤ begins p → ∀ Y u z, G (Function.update Y p u) z = G Y z
  late : ∀ (p : Tile w), ends p ≤ i → ∀ Y u z, G (Function.update Y p u) z = G Y (z+gain n Y p u)

structure Budget [NeZero n] (i : ℕ) (a b : ℝ) (G : Score w n) : Prop extends Local i G where
  nn : ∀ Y z, 0 ≤ G Y z
  cap : ∀ Y z, G Y z ≤ a
  mass : ∀ Y (p : Tile w) (r : Token p → Floor n), Function.Injective r →
    ∑ u, G Y (r u) ≤ b * ((p.1.val:ℝ)+1)

def fixAt (v : ℕ) (z : Floor n) (G : Score w n) (Y : Draw w) : ℝ :=
  G Y (z-drift n Y v)

def Behind (j : ℕ) (f : Draw w → ℝ) : Prop :=
  ∀ p : Tile w, j ≤ begins p → ∀ Y u, f (Function.update Y p u) = f Y

def Ahead (j : ℕ) (f : Draw w → ℝ) : Prop :=
  ∀ p : Tile w, ends p ≤ j → ∀ Y u, f (Function.update Y p u) = f Y

end Sway

end CoulombBEC
