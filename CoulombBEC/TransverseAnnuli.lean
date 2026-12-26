module

public import CoulombBEC.TransverseArea

/-!
# Inverse-square mass inside and outside the spread of a single tile
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace Sway

variable {Ω : Type} {n : ℕ} [NeZero n] {r : Ω → Floor n} {a : Floor n}

theorem annulus (hr : Function.Injective r) (S : Finset Ω) {R : ℕ}
    (h : ∀ u ∈ S, R ≤ reach a (r u)) (h' : ∀ u ∈ S, reach a (r u) ≤ 4*R) :
    ∑ u ∈ S, fall a (r u) ≤ 64 := by
  apply (area_mass h).trans
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (area_cell hr h')
  push_cast at hv
  rw [decay,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  apply hv.trans
  nlinarith [Nat.cast_nonneg (α:=ℝ) R]

theorem inner_mass (hr : Function.Injective r) (S : Finset Ω) (k : ℕ)
    (h : ∀ u ∈ S, reach a (r u) ≤ width k) :
    ∑ u ∈ S, fall a (r u) ≤ 64*((k:ℝ)+1) := by
  classical
  induction k generalizing S with
  | zero =>
    have hd := area_cell hr h
    norm_num [width] at hd
    apply (sum_le_sum (s:=S) fun u _ ↦ fall_le a (r u)).trans
    rw [sum_const,nsmul_eq_mul]
    norm_num
    exact_mod_cast (show S.card ≤ 64 by omega)
  | succ k ih =>
    rw [← sum_filter_add_sum_filter_not S (fun u ↦ reach a (r u) ≤ width k)]
    refine (add_le_add (ih _ (fun _ hu ↦ (mem_filter.mp hu).2))
      (annulus (R:=width k) hr _ (fun u hu ↦ le_of_not_ge (mem_filter.mp hu).2)
        (fun u hu ↦ ?_))).trans_eq ?_
    · simpa only [width,pow_succ',Nat.mul_comm] using h u (mem_filter.mp hu).1
    · push_cast
      ring

theorem image_mass [Fintype Ω] (hr : Function.Injective r) {k : ℕ}
    (hc : Fintype.card Ω = width k ^ 2) (a : Floor n) :
    ∑ u, fall a (r u) ≤ 65*((k:ℝ)+1) := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun u ↦ reach a (r u) ≤ width k)]
  have hh : (∑ u ∈ univ.filter (fun u ↦ ¬reach a (r u) ≤ width k), fall a (r u)) ≤ 1 := by
    apply (area_mass (R:=width k) fun u hu ↦ le_of_not_ge (mem_filter.mp hu).2).trans
    have hd : (univ.filter (fun u ↦ ¬reach a (r u) ≤ width k)).card ≤ width k ^ 2 :=
      (card_filter_le _ _).trans_eq (card_univ.trans hc)
    have ht := Nat.cast_le (α:=ℝ) |>.mpr hd
    push_cast at ht
    rw [decay,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact ht.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  refine (add_le_add (inner_mass hr _ k (fun _ hu ↦ (mem_filter.mp hu).2)) hh).trans ?_
  linarith [Nat.cast_nonneg (α:=ℝ) k]

end Sway

end CoulombBEC
