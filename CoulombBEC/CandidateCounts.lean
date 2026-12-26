module

public import CoulombBEC.RejectionCost

/-!
# Candidate sets and exact short-track counts at grid destinations
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ R : ℝ} {j : PathGrid b τ} {I : Finset (Fin b.N)}
    {X Y : j.Point} {z : Site} {x : j.Tracks}

def binAt (j : PathGrid b τ) (Y : j.Point) (R : ℝ) (z : Site) :=
  univ.filter (fun i ↦ siteRadius b.side (meshSite (Y i)-z) ≤ R)

theorem in_bin {i : Fin b.N} :
    i ∈ j.binAt Y R z ↔ siteRadius b.side (meshSite (Y i)-z) ≤ R := by simp [binAt]

theorem bin_sum (j : PathGrid b τ) (Y : j.Point) (R : ℝ) (z : Site) (w : Fin b.N → ℝ) :
    (∑ i ∈ j.binAt Y R z, w i) =
      ∑ i, w i * reached b.side R (meshSite (Y i)-z) := by
  simp only [binAt,sum_filter,reached,mul_ite,mul_one,mul_zero]

theorem bin_hits (j : PathGrid b τ) (Y : j.Point) (R : ℝ) (z : Site) :
    ((j.binAt Y R z).card:ℝ) = localHits b R z (meshConfig Y) := by
  simpa only [sum_const,nsmul_eq_mul,mul_one,one_mul] using! j.bin_sum Y R z (fun _ ↦ 1)

theorem bin_density (hr : 0 ≤ R) (Y : j.Point) (z : Site) :
    halfTail 3 R * (j.binAt Y R z).card ≤ localDensity b z (meshConfig Y) * b.density := by
  rw [bin_hits,localDensity,div_mul_cancel₀ _ b.density_pos.ne',localHits,mul_sum]
  exact sum_le_sum (fun _ _ ↦ reached_half b.side_pos hr _)

theorem bin_exact (j : PathGrid b τ) (Y : j.Point) (R : ℝ) (z : Site) (x : j.Tracks) :
    j.supply (j.binAt Y R z) x + j.longHits R z (bringHome Y x) =
      (j.binAt Y R z).card := by
  rw [supply,bin_sum,longHits,finish,home_last,← sum_add_distrib,bin_hits]
  apply sum_congr rfl
  intro i _
  rw [← add_mul,← j.retained_eq Y x i]
  by_cases h : j.short (bringHome Y x) i
  · rw [flag_yes h,flag_no (not_not.mpr h),add_zero,one_mul]; rfl
  rw [flag_no h,flag_yes h,zero_add,one_mul]; rfl

theorem Frozen.bin (h : j.Frozen I X Y) (hc : I.card ≤ 2)
    (w : Fin b.N → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (R : ℝ) (z : Site) :
    (∑ i ∈ j.binAt X R z, w i) ≤ (∑ i ∈ j.binAt Y R z, w i) + 2 := by
  rw [bin_sum,bin_sum]
  have hh (i : Fin b.N) (_ : i ∈ univ) : w i * reached b.side R (meshSite (X i)-z) ≤
      w i * reached b.side R (meshSite (Y i)-z) + if i ∈ I then 1 else 0 := by
    by_cases hi : i ∈ I
    · rw [ite_eq_left hi]
      unfold reached
      split_ifs <;> linarith only [hw i,hw' i]
    rw [ite_eq_right hi,add_zero,h i hi]
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter] at he
  exact he.trans (add_le_add le_rfl (by exact_mod_cast hc))

theorem Frozen.capacity (h : j.Frozen I X Y) (hc : I.card ≤ 2) (R : ℝ) (z : Site) :
    ((j.binAt X R z).card:ℝ) ≤ (j.binAt Y R z).card + (2:ℝ) := by
  simpa using h.bin hc (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) R z

theorem Frozen.shortage (h : j.Frozen I X Y) (hc : I.card ≤ 2) (R : ℝ) (z : Site) (x : j.Tracks) :
    j.supply (j.binAt X R z) x ≤ j.supply (j.binAt Y R z) x + 2 :=
  h.bin hc (fun i ↦ j.retained (x i)) (fun _ ↦ flag_nn _) (fun _ ↦ flag_le _) R z

end PathGrid

end CoulombBEC
