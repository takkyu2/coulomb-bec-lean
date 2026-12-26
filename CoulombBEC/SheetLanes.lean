module

public import CoulombBEC.SheetProperties
public import CoulombBEC.SlabTransfers

/-!
# Each individual translated weight meets the path corridor bounds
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

def ceiling (g : Gate) := 1 + densityCap + PathGrid.coverScale g

theorem ceiling_large (g : Gate) : 1 ≤ ceiling g := by
  unfold ceiling
  linarith only [densityCap_pos,PathGrid.coverScale_pos g]

theorem ceiling_cloud (g : Gate) : 2*cloudHeight 1 ≤ ceiling g := by
  unfold ceiling densityCap
  linarith only [peak_one,PathGrid.coverScale_pos g]

theorem ceiling_cover (g : Gate) : PathGrid.coverScale g ≤ ceiling g := by
  unfold ceiling
  linarith only [densityCap_pos]

def parcel (j : PathGrid b τ) (i : Cell n) :=
  normalized j.m (moved (cloudPDF b.side 1) (meshSite i))

variable (h : Fits j E δ 1 a) (hd : n ∣ j.m.val)

include h hd

theorem unit_parcel (i : Sway.Square k) : (𝔼 x,parcel j (a i) x) = 1 :=
  normalized_mean (lt_of_lt_of_le (by norm_num) (h.parcel_low hd i))

theorem parcel_face (g : Gate) (i : Sway.Square k) :
    j.Face g (ceiling g) (meshSite (a i)) (parcel j (a i)) := by
  have hh := h.parcel_low hd i
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hh
  have hb : (normalizer j.m (moved (cloudPDF b.side 1) (meshSite (a i))))⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hp.le) (cloud_nn zero_lt_one _ _),
    ?_,(unit_parcel h hd i).le.trans (ceiling_large g)⟩
  intro x
  by_cases hx : parcel j (a i) x = 0
  · rw [hx]
    exact mul_nonneg (zero_le_one.trans (ceiling_large g)) (j.coverWeight_nn ..)
  have hc : cloudPDF b.side 1 (meshSite x - meshSite (a i)) ≠ 0 := right_ne_zero_of_mul hx
  have hr : siteRadius b.side (meshSite x - meshSite (a i)) ≤ g.radius :=
    (cloudPDF_ne zero_lt_one hc).le.trans (by linarith only [g.radius_floor])
  rw [PathGrid.coverWeight,reached,ite_eq_left hr,mul_one]
  refine (mul_le_mul_of_nonneg_right hb (cloud_nn zero_lt_one b (meshSite x - meshSite (a i)))).trans ?_
  rw [cloudPDF,mul_comm (b.side^3),← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (smear_bounds zero_lt_one _ _).2 zero_le_two).trans
      (ceiling_cloud g)) b.vol_pos.le

end Fluct

end CoulombBEC
