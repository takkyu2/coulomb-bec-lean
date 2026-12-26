module

public import CoulombBEC.PathGeometry

/-!
# A fifth-power influence remains controlled all the way to the contact point
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}

namespace Isolated
variable (h : Isolated ℓ σ i j X)
include h

theorem nearest' (hk : k ≠ j) : sep ℓ i j X ≤ sep ℓ j k X := by
  by_cases ht : k = i
  · rw [ht,sep_swap ℓ i j X]
  linarith [h.distant' (mem_spectators.mpr ⟨hk,ht⟩),h.pos]

theorem closer (hn : k ≠ l) (hs : sep ℓ k l X < sep ℓ i j X) : k ∈ spectators i j := by
  refine mem_spectators.mpr ⟨?_,?_⟩
  · rintro rfl
    exact hs.not_ge (h.nearest' hn.symm)
  rintro rfl
  exact hs.not_ge (h.nearest hn.symm)

theorem step_influence (hk : k ∈ spectators i j) {y : Space} (hy : ‖y‖ ≤ sep ℓ i j X)
    {t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) :
    influence ℓ (labelStep ℓ X k y t) (i,j) k ≤ 32 * influence ℓ X (i,j) k := by
  obtain ⟨hj,hi⟩ := mem_spectators.mp hk
  have hu : ‖y‖ < ℓ/2 := by linarith [h.hl,h.upper]
  have he := sep_labelStep h.hl X hi.symm hu ht
  have hx := h.distant hk
  have hp := h.pos
  have ha : 0 < sep ℓ i k X := by linarith
  have hb : 0 < sep ℓ i k (labelStep ℓ X k y t) := by linarith
  have hv : reach ℓ (labelStep ℓ X k y t) (i,j) k ≤ 2 * reach ℓ X (i,j) k := by
    simp only [reach,ite_eq_right hi,sep_labelStep_fixed ℓ X hi.symm hj.symm]
    rw [← mul_div_assoc,div_le_div_iff₀ hb ha]
    nlinarith [mul_le_mul_of_nonneg_left (show sep ℓ i k X ≤
      2 * sep ℓ i k (labelStep ℓ X k y t) by linarith) hp.le]
  simpa only [influence,mul_pow,show (2:ℝ)^5 = 32 by norm_num] using
    pow_le_pow_left₀ (reach_nn h.hl _ _ _) hv 5

end Isolated

end CoulombBEC
