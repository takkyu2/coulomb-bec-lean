module

public import CoulombBEC.SampleMaskSlope

/-!
# A smooth cover with constants independent of the number and location of centers
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {J : Type} [Fintype J] {b : Box} {s K B : ℝ} {a : J → Site} {μ : J → ℝ}
    {g : Site → ℝ}

def paintTax (K : ℝ) := 4*K^3 + 2*K^2*(entryCost*outerVolume)

theorem paintTax_nn (hk : 1 ≤ K) : 0 ≤ paintTax K := by
  have := zero_lt_one.trans_le hk
  have := entryCost_nn
  have := outerVolume_pos
  unfold paintTax
  positivity

theorem SpatialRule.paint_regular (m : SpatialRule b s a μ)
    (hk : 1 ≤ K) (hc : ComparableWeight b.side K g)
    (hn : ∀ z, 0 < g z) (hh : ∀ z, g z ≤ 1/4) :
    RegularMask b (paintTax K) (painted b.side a μ g) := by
  have hp := m.paint_pos hk hc hn
  have ht := zero_lt_one.trans_le hk
  have hu := entryCost_nn
  have hv := outerVolume_pos
  have he (i : Fin b.N) : maskAt (painted b.side a μ g) i = rayLength (brush b a μ g i) := by
    funext X
    rw [maskAt,rayLength,m.brush_mass hn]
  refine ⟨fun z ↦ (hp z).le,m.paint_half hh,painted_cont ..,?_,?_,?_,paintTax_nn hk⟩
  · intro x y hxy
    have hh' := (m.paint_bounds hk hc hn x).2.trans
      (mul_le_mul_of_nonneg_left ((hc x y hxy).trans (mul_le_mul_of_nonneg_left
        (m.paint_bounds hk hc hn y).1 ht.le)) (by positivity))
    refine hh'.trans ?_
    rw [paintTax,add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (mul_nonneg (by positivity) (hp y).le)
  · intro i
    rw [he]
    exact (BoxSmooth.finSum (s:=univ) fun y _ ↦ (m.brush_smooth g i y).sq).sqrt
      (fun X ↦ by rw [m.brush_mass hn]; exact hp _)
  intro i X
  rw [he]
  refine (positive_ray_cost b.side_pos (m.brush_smooth g i) X
    (by rw [m.brush_mass hn]; exact hp _)).trans ((m.brush_bound hk hc hn i X).trans ?_)
  have hh' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (m.paint_bounds hk hc hn (site X i)).1 ht.le) (mul_nonneg hu hv.le)
  rw [paintTax,add_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hp _).le) (hh'.trans_eq (by ring))

theorem regular_cover (hl : 40 < b.side/2) (hk : 1 ≤ K) (hb : 1 ≤ B)
    (hc : ComparableWeight b.side K g) (hn : ∀ z, 0 < g z) (hh : ∀ z, g z ≤ B) :
    ∃ w : Site → ℝ, RegularMask b (paintTax K) w ∧
      (∀ z, g z ≤ (8*B*K) * w z) ∧ ∀ z, w z ≤ K * g z := by
  obtain ⟨t,μ,m⟩ := spatial_rule (by norm_num : 0 < (1:ℝ)/2) (by norm_num) hl
  let f := fun z ↦ g z / (4*B)
  have ht := zero_lt_one.trans_le hb
  have ha := zero_lt_one.trans_le hk
  have hf : ComparableWeight b.side K f := by
    intro x y h
    rw [show K*f y = K*g y/(4*B) from (mul_div_assoc _ _ _).symm]
    exact div_le_div_of_nonneg_right (hc x y h) (by positivity)
  have hn' (z) : 0 < f z := div_pos (hn _) (by positivity)
  have hh' (z) : f z ≤ 1/4 := by
    rw [show f z = g z/(4*B) from rfl,div_le_iff₀ (by positivity)]
    linarith only [hh z]
  refine ⟨_,m.paint_regular hk hf hn' hh',?_,?_⟩
  · intro z
    have h := (m.paint_bounds hk hf hn' z).1
    rw [show f z = g z/(4*B) from rfl,div_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by ring)
  intro z
  refine (m.paint_bounds hk hf hn' z).2.trans ?_
  rw [show f z = g z/(4*B) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have := hn z
  linarith only [mul_le_mul_of_nonneg_right (show 2 ≤ 4*B by linarith only [hb])
    (by positivity : 0 ≤ K*g z)]

end CoulombBEC
