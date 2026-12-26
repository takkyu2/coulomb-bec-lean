module

public import CoulombBEC.ThinPacking

/-!
# Weighted counting inequality for a complete labelled configuration
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

attribute [local instance] site_neg_invariant

variable {b : Box} {s K A : ℝ} {X : Torus b.N} {w : Site → ℝ}

def siteTally {N : ℕ} (w : Site → ℝ) (X : Torus N) := ∑ i, w (site X i)
def maskAt {N : ℕ} (w : Site → ℝ) (i : Fin N) (X : Torus N) := Real.sqrt (w (site X i))
def physicalMass (ℓ : ℝ) (w : Site → ℝ) := ℓ^3 * ∫ z, w z

theorem tally_cont (hw : Continuous w) {N : ℕ} :
    Continuous (siteTally (N:=N) w) :=
  continuous_finsetSum _ fun i _ ↦ hw.comp (continuous_site i)

theorem spot_cont (hs : 0 < s) (X : Torus b.N) (i : Fin b.N) :
    Continuous (spot b s X i) :=
  (smear_cont (half_pos hs) _).comp (continuous_const.sub continuous_id)

theorem spot_mean (hs : 0 < s) (hl : s < b.side) (X : Torus b.N) (i : Fin b.N) :
    (∫ z, spot b s X i z) * b.volume = 1 := by
  unfold spot
  rw [integral_sub_left_eq_self,smear_total b.side_pos (half_pos hs)
    (by linarith only [hl])]
  exact div_mul_cancel₀ _ b.vol_pos.ne'

theorem count_packing (hs : 0 < s) (ht : s < 1) (hl : 1 ≤ b.side) (hd : 1 ≤ b.density)
    (hk : 0 ≤ K) (ha : 0 ≤ A) (hw : ComparableWeight b.side K w)
    (hn : ∀ z, 0 ≤ w z) (hc : Continuous w) (X : Torus b.N) :
    A * siteTally w X - (4*b.density)⁻¹ * directedPairs b s (maskAt w) X ≤
      packingFee s K A * b.density * physicalMass b.side w := by
  let t := fun i ↦ A*w (site X i) - (4*b.density)⁻¹ * (closeWeight (closePair b s X) i *
    w (site X i))
  have hi (i : Fin b.N) (_ : i ∈ univ) :
      Integrable (fun z ↦ t i * spot b s X i z) volume :=
    (cont_int (spot_cont hs X i)).const_mul _
  have hh := integral_mono (integrable_finsetSum univ hi)
    ((cont_int (μ:=volume) hc).const_mul (packingFee s K A * b.density))
    (fun z ↦ thin_packing hs ht hd hk ha hw hn X z)
  have hg := mul_le_mul_of_nonneg_right hh b.vol_pos.le
  rw [integral_finsetSum _ hi,integral_const_mul,sum_mul] at hg
  simp only [integral_const_mul,mul_assoc (t _),spot_mean hs (ht.trans_le hl),mul_one] at hg
  simp only [t,sum_sub_distrib,← mul_sum] at hg
  simp only [siteTally,directedPairs,markedLoad,maskAt,Real.sq_sqrt (hn _),physicalMass]
  exact hg.trans_eq (by rw [mul_assoc,mul_comm (∫ z, w z)]; rfl)

end CoulombBEC
