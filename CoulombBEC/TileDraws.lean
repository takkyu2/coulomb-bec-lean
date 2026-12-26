module

public import CoulombBEC.TileScales

/-!
# Centered drift and its speed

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

variable {w : ℕ}

abbrev Tile (w : ℕ) := Fin (w+1) × Fin (w+1)
def begins (p : Tile w) : ℕ := p.2.val * span p.1.val

abbrev Token (p : Tile w) := Fin 2 → Fin (width p.1.val)
abbrev Draw (w : ℕ) := ∀ p : Tile w, Token p

theorem fresh {j i k : ℕ} (hw : i ≤ w) (hd' : 2*span k ≤ i-j) :
    ∃ p : Tile w, j ≤ begins p ∧ begins p + span p.1 ≤ i ∧ p.1.val = k := by
  have hs := span_pos k
  have hkw : k < w+1 := by have := (dims k).2.2; omega
  let b := j / span k + 1
  have hbw : b < w+1 := by have := Nat.div_le_self j (span k); omega
  refine ⟨(⟨k,hkw⟩,⟨b,hbw⟩),?_,?_,?_⟩
  · change j ≤ (j/span k+1)*span k
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add (span_pos k)).le
  · change (j/span k+1)*span k + span k ≤ i
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self j (span k)
    omega
  · rfl

def travel (p : Tile w) (i : ℕ) : ℝ := (min (i-begins p) (span p.1.val) : ℕ)

def tileSlope (p : Tile w) (u : Token p) (a : Fin 2) : ℝ :=
  ((u a).val - ((width p.1.val : ℝ)-1)/2)/(span p.1.val : ℝ)

theorem speed (p : Tile w) (u : Token p) (a : Fin 2) :
    |tileSlope p u a| ≤ maxSpeed p.1.val := by
  have hr : (0 : ℝ) < span p.1.val := by exact_mod_cast span_pos _
  have hu : ((u a).val : ℝ)+1 ≤ width p.1.val := by exact_mod_cast (u a).isLt
  rw [tileSlope,abs_div,abs_of_pos hr,maxSpeed,← div_div,div_le_div_iff_of_pos_right hr,abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (u a).val]
  · linarith

theorem travel_one (p : Tile w) {i : ℕ} (hi : i / span p.1.val = p.2.val) :
    travel p (i+1) - travel p i = 1 := by
  have h := Nat.div_mul_le_self i (span p.1.val)
  have h' := Nat.lt_div_mul_add (a := i) (span_pos p.1.val)
  rw [hi] at h h'
  unfold travel begins
  rw [show min (i+1-p.2.val*span p.1.val) (span p.1.val) =
    min (i-p.2.val*span p.1.val) (span p.1.val)+1 from by omega]
  push_cast
  ring

theorem travel_zero (p : Tile w) {i : ℕ} (hi : i / span p.1.val ≠ p.2.val) :
    travel p (i+1) - travel p i = 0 := by
  have h : ¬(p.2.val*span p.1.val ≤ i ∧ i < p.2.val*span p.1.val+span p.1.val) :=
    fun ⟨hl,hu⟩ => hi (Nat.div_eq_of_lt_le hl (by rw [add_mul,one_mul]; exact hu))
  unfold travel begins
  rw [sub_eq_zero]
  congr 1
  omega

def offsetAt (Y : Draw w) (i : ℕ) (a : Fin 2) : ℝ :=
  ∑ p : Tile w, travel p i * tileSlope p (Y p) a

theorem offset_zero (Y : Draw w) (a : Fin 2) : offsetAt Y 0 a = 0 := by
  simp [offsetAt,travel]

theorem offset_step (Y : Draw w) {i : ℕ} (hi : i ≤ w) (a : Fin 2) :
    |offsetAt Y (i+1) a - offsetAt Y i a| ≤ 1 := by
  rw [offsetAt,offsetAt,← sum_sub_distrib,Fintype.sum_prod_type]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k : Fin (w+1), maxSpeed k.val := by
      apply sum_le_sum
      intro k _
      let b : Fin (w+1) := ⟨i/span k,by have := Nat.div_le_self i (span k); omega⟩
      rw [sum_eq_single b,← sub_mul,travel_one _ (i := i) rfl,one_mul]
      · exact speed _ _ _
      · intro c _ hc
        rw [← sub_mul,travel_zero _ (i := i) (fun he => hc (Fin.ext he.symm)),zero_mul]
      · simp
    _ ≤ 1 := by
      rw [Fin.sum_univ_eq_sum_range maxSpeed]
      exact cumulative _

theorem offset_early (Y : Draw w) (p : Tile w) (u : Token p) {i : ℕ} (hi : i ≤ begins p)
    (a : Fin 2) : offsetAt (Function.update Y p u) i a = offsetAt Y i a := by
  apply sum_congr rfl
  intro r _
  by_cases h : r = p
  · subst r
    simp [travel,Nat.sub_eq_zero_of_le hi]
  · rw [Function.update_of_ne h]

theorem offset_done (Y : Draw w) (p : Tile w) {i : ℕ} (hi : begins p+span p.1 ≤ i)
    (a : Fin 2) : ∃ x : ℝ, ∀ u : Token p,
      offsetAt (Function.update Y p u) i a = x + (u a).val := by
  refine ⟨(∑ r ∈ univ.erase p, travel r i * tileSlope r (Y r) a) - ((width p.1 : ℝ)-1) / (2:ℝ),?_⟩
  intro u
  rw [offsetAt,← sum_erase_add _ _ (mem_univ p)]
  have he : (∑ r ∈ univ.erase p, travel r i * tileSlope r (Function.update Y p u r) a) =
      ∑ r ∈ univ.erase p, travel r i * tileSlope r (Y r) a := by
    apply sum_congr rfl
    intro r hr
    rw [Function.update_of_ne (mem_erase.mp hr).1]
  rw [he,Function.update_self,show travel p i = (span p.1:ℝ) from by
    unfold travel; rw [min_eq_right (by omega)],tileSlope,
    mul_div_cancel₀ _ (show (span p.1:ℝ) ≠ 0 by exact_mod_cast (span_pos _).ne')]
  ring

end Sway

end CoulombBEC
