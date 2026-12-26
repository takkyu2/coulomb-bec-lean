module

public import CoulombBEC.SheetSpectrum
public import CoulombBEC.CorridorScale
public import CoulombBEC.SlabFrame
public import CoulombBEC.DoubleLoss

/-!
# A discrete collection of disjoint unit clouds has height inversely proportional to area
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

def profile (b : Box) (R : ℝ) (a : Sway.Square k → Cell n) :=
  sheet (cloudPDF b.side R) a

def area (k : ℕ) := (width k:ℝ)^2
def cap (b : Box) (k : ℕ) (K : ℝ) := K*b.volume / area k
def spectral := (cloudEnvelope 1)^2

theorem area_pos (k : ℕ) : 0 < area k := by
  exact pow_pos (by exact_mod_cast (dims k).1 : 0 < (width k:ℝ)) _

theorem area_one (k : ℕ) : 1 ≤ area k := by
  have h : (1:ℝ) ≤ width k := by exact_mod_cast (dims k).1
  unfold area
  nlinarith

theorem cap_nn (b : Box) (k : ℕ) (hk : 0 ≤ K) : 0 ≤ cap b k K :=
  div_nonneg (mul_nonneg hk b.vol_pos.le) (area_pos k).le

theorem cloud_nn (hr : 0 < R) (b : Box) (z : Site) : 0 ≤ cloudPDF b.side R z :=
  mul_nonneg b.vol_pos.le (smear_bounds hr _ z).1

theorem profile_sum (a : Sway.Square k → Cell n) (b : Box) (R : ℝ) (z : Site) :
    profile b R a z =
      (∑ i,cloudPDF b.side R (z-meshSite (a i))) / area k := by
  simp only [profile,sheet,moved,expect_eq_sum_div_card,card_univ,square_size,Nat.cast_pow,area]

theorem profile_bound (hd : g.Grid b n) (hi : Function.Injective a)
    (hr : 0 < R) (hs : R ≤ g.radius) (z : Site) :
    profile b R a z ≤ cap b k (cloudHeight R) := by
  rw [profile_sum,cap]
  refine div_le_div_of_nonneg_right ?_ (area_pos k).le
  by_cases hx : ∃ i, cloudPDF b.side R (z-meshSite (a i)) ≠ 0
  · obtain ⟨i,hi'⟩ := hx
    rw [sum_eq_single_of_mem i (mem_univ i),mul_comm (cloudHeight R)]
    · exact mul_le_mul_of_nonneg_left (smear_bounds hr _ _).2 b.vol_pos.le
    intro l _ hl
    by_contra hh
    exact hl (hi (hd.unique ((cloudPDF_ne hr hh).le.trans hs)
      ((cloudPDF_ne hr hi').le.trans hs)))
  push Not at hx
  rw [sum_eq_zero fun i _ ↦ hx i]
  exact mul_nonneg (cloudHeight_pos hr).le b.vol_pos.le

theorem profile_weight (hd : g.Grid b n) (hi : Function.Injective a)
    (hr : 1 ≤ R) (hs : R ≤ g.radius) (hl : R < b.side/2) (hk : cloudHeight R ≤ K) :
    Weight b.side (profile b R a) spectral (cap b k K) := by
  have hp : 0 < R := by linarith
  have hc := cloudPDF_cont hp b.side
  refine ⟨sheet_cont hc _,fun z ↦ Finset.expect_nonneg fun _ _ ↦ cloud_nn hp _ _,
    (sheet_total hc _).trans (cloudPDF_total b.side_pos hp hl),?_,
    sheet_band b.side_pos hr hl _⟩
  intro z
  exact (profile_bound hd hi hp hs z).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk b.vol_pos.le) (area_pos _).le)

end Fluct

end CoulombBEC
