module

public import CoulombBEC.OffDiagonalMoment
public import CoulombBEC.ShortIncidence

/-!
# Short Coulomb cross terms with their exact density scaling
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {ψ : Amp b.N} {F : FieldFn b.N} {R : ℝ}

def crossed {N : ℕ} (g : Site → ℝ) (i : Fin N) (X : Torus N) :=
  offSquare (univ.erase i) fun j ↦ g (relativeSite i j X)

def crossedCost (d R : ℝ) := fiveMarginal * (8*π*R/d + (2*π*R^2)^2)^2

theorem crossed_scale {v n : ℝ} (hv : 0 < v) (hn : 0 < n) (R : ℝ) :
    n^2 * (fiveMarginal * (2*(4*π*R/v) + n*(2*π*R^2/v)^2)^2) =
      (n/v)^4 * crossedCost (n/v) R := by
  unfold crossedCost
  field_simp
  ring

theorem Ground.crossed_ball (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hd : 1 ≤ b.density) (hF : RealWave F ψ) (hr : 0 < R) (hs : R < b.side/2)
    (i : Fin b.N) :
    let g := ballKernel b.side R 1
    Integrable (fun X ↦ crossed g i X^2) (positionLaw F) ∧
    (∫ X, crossed g i X^2 ∂positionLaw F) ≤
      b.density^4 * crossedCost b.density R := by
  have hi := ballKernel_int b.side_pos hr hs
  have he := ballKernel_integral b.side_pos hr hs
  have h2 : Integrable (fun z ↦ ballKernel b.side R 1 z^2) volume := by
    simp_rw [ballKernel_sq]; exact hi 0
  have ha : ∫ z, ballKernel b.side R 1 z^2 = 4*π*R/b.side^3 := by
    simp_rw [ballKernel_sq,he 0,ballMass]
    push_cast
    ring
  have hb : ∫ z, ballKernel b.side R 1 z = 2*π*R^2/b.side^3 := by
    rw [he 1,ballMass]
    push_cast
    ring
  obtain ⟨ht,hx⟩ := h.off_moment hl hd hF (hi 1) (ballKernel_nn _ _ _) h2
    (notMem_erase i (univ : Finset (Fin b.N)))
  rw [ha,hb] at hx
  refine ⟨ht,hx.trans (le_trans ?_ (crossed_scale b.vol_pos b.num_pos R).le)⟩
  have hn := fiveMarginal_nn
  have hc : ((univ.erase i).card:ℝ) ≤ b.N := by
    exact_mod_cast (card_le_univ (univ.erase i)).trans (Fintype.card_fin b.N).le
  have hp := b.side_pos
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    (sq_nonneg _))) _) hn) (by positivity) (by positivity)

end CoulombBEC
