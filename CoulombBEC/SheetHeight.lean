module

public import CoulombBEC.SheetCloud

/-!
# A constant support threshold and an envelope with a unit collar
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

def peak := cloudHeight 1 + cloudHeight 2
def densityCap := 2*peak
def buffer := 4*densityCap / cloudHeight 2
def threshold := 2*buffer

theorem peak_one : cloudHeight 1 ≤ peak := le_add_of_nonneg_right (cloudHeight_pos zero_lt_two).le
theorem peak_two : cloudHeight 2 ≤ peak := le_add_of_nonneg_left (cloudHeight_pos zero_lt_one).le
theorem peak_pos : 0 < peak := (cloudHeight_pos zero_lt_one).trans_le peak_one
theorem densityCap_pos : 0 < densityCap := mul_pos zero_lt_two peak_pos
theorem buffer_pos : 0 < buffer :=
  div_pos (mul_pos (by norm_num) densityCap_pos) (cloudHeight_pos zero_lt_two)
theorem threshold_pos : 0 < threshold := mul_pos zero_lt_two buffer_pos

theorem buffer_eq : buffer * cloudHeight 2 = 4*densityCap :=
  div_mul_cancel₀ _ (cloudHeight_pos zero_lt_two).ne'

def near (b : Box) (a : Sway.Square k → Cell n) (z : Site) :=
  ∃ i, siteRadius b.side (z-meshSite (a i)) ≤ 1

theorem profile_live {z : Site} (h : profile b 1 a z ≠ 0) : near b a z := by
  by_contra hn
  apply h
  rw [profile_sum,sum_eq_zero,zero_div]
  intro i _
  by_contra h
  exact hn ⟨i,(cloudPDF_ne zero_lt_one h).le⟩

theorem profile_above {z : Site} (h : near b a z) :
    cap b k (cloudHeight 2) ≤ profile b 2 a z := by
  obtain ⟨i,hi⟩ := h
  rw [profile_sum,cap,mul_comm (cloudHeight 2)]
  refine div_le_div_of_nonneg_right ?_ (area_pos _).le
  refine le_trans ?_ (single_le_sum (f:=fun i ↦ cloudPDF b.side 2 (z-meshSite (a i)))
    (fun _ _ ↦ cloud_nn zero_lt_two _ _) (mem_univ i))
  rw [cloudPDF,smearKernel,smearRad_near zero_lt_two (radius_nn b.side_pos _) (by linarith)]
  exact le_rfl

end Fluct

end CoulombBEC
