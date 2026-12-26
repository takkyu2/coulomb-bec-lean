module

public import CoulombBEC.CellSources

/-!
# A uniform barrier estimate for the network and its source
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {δ ε : ℝ} {a : J → Site} {μ : J → ℝ}
variable {ℓ R s : ℝ} {w : Bool} {x y : Site}
attribute [local instance] site_neg_invariant
variable {i j : Fin b.N} {X : Torus b.N}
variable {f : J → ℝ} {κ : ℝ}
variable {t : Finset Site} {p : Pricing}

def shadeCost (b : Box) (R : ℝ) := 258 * b.density / R

theorem shade_local (ht : Spaced b.side R t) (hr : 0 < R) (x y : Site) :
    smearKernel b.side 16 (x-y) * (shade b.side R t x - shade b.side R t y) ≤
      smearKernel b.side 16 (x-y) * (128/R) := by
  rcases le_or_gt 16 (siteRadius b.side (x-y)) with h|h
  · simp only [smearKernel,smearRad_far (by norm_num : (0:ℝ)<16) h,zero_mul,le_refl]
  refine mul_le_mul_of_nonneg_left ((ht.shade_slope b.side_pos hr x y).trans ?_)
    (smear_bounds (by norm_num) _ _).1
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) hr.le

theorem barrier_bound (m : SpatialRule b s a μ) (k : LightWalk b R κ)
    (ht : Spaced b.side R t) (hr : 8 ≤ R) (y : J) :
    networkL (links b a μ κ) (cellCut b a R t) y +
      cellSource b a μ R t y ≤ shadeCost b R * μ y := by
  have h0 := b.density_pos
  have hy := m.pos y
  have hR : 0 < R := by linarith
  let W := cellCut b a R t
  have he (z : J) :
      links b a μ κ y z * (W y-W z) ≤ b.density * μ y *
        (μ z * smearKernel b.side 16 (a y-a z) * (128/R) + μ z * κ) := by
    have hn : W y-W z ≤ 1 :=
      (sub_le_self _ (shade_nn ..)).trans (ht.shade_le b.side_pos hR _)
    unfold links
    rw [mul_assoc (b.density * μ y),mul_assoc (μ z),add_mul,mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_pos h0 hy).le
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (shade_local ht hR _ _) (m.pos z).le
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right k.pos.le hn) (m.pos z).le
  refine (add_le_add (sum_le_sum (s:=univ) (fun z _ ↦ he z)) (m.source_bound ht hr y)).trans ?_
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,m.total]
  have hb := mul_le_mul_of_nonneg_right (m.norm16 (a y)).2
    (show 0 ≤ 128/R by positivity)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hb k.cut) (mul_pos h0 hy).le)
    le_rfl).trans ?_
  exact le_of_eq (by unfold shadeCost; ring)

structure OuterScale (p : Pricing) (R : ℝ) : Prop where
  size : 40 ≤ R
  absorb : p.T * 258 / R ≤ neutralMass 16 / 8

theorem outer_scale (p : Pricing) : ∃ R, OuterScale p R := by
  have h := neutralMass_pos (by norm_num : (0:ℝ)<16)
  let R := max 40 (p.T*258 / (neutralMass 16/8))
  have hr : 40 ≤ R := le_max_left ..
  refine ⟨R,hr,?_⟩
  rw [div_le_iff₀ (by linarith),mul_comm (neutralMass 16/8),← div_le_iff₀ (by positivity)]
  exact le_max_right ..

theorem OuterScale.covers (k : OuterScale p R) (b : Box) (hn : ∀ y, 0 ≤ μ y)
    {h : J → ℝ} (hh : ∀ y, 0 ≤ h y) :
    p.T * (shadeCost b R * ∑ y, μ y * h y) ≤
      b.volume/2 * transportGain b μ h := by
  have hv := b.vol_pos
  rw [transportGain,neutralGain,shadeCost]
  have he : b.volume/2 * (b.density * (neutralMass 16 / (4*b.volume)) * ∑ y, μ y * h y) =
      (neutralMass 16/8) * (b.density * ∑ y, μ y * h y) := by field_simp; ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right k.absorb
    (mul_nonneg b.density_pos.le (sum_nonneg fun y _ ↦ mul_nonneg (hn y) (hh y))))
  exact le_of_eq (by ring)

end CoulombBEC
