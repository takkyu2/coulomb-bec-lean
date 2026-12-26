module

public import CoulombBEC.CharacteristicReference

/-!
# A finite density bound for the full lattice characteristic function
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {b : Box} {F : FieldFn b.N} {ψ : Amp b.N} {P R δ η L : ℝ} {r : Site}

def kineticCost (P R d A δ η L : ℝ) :=
  η * (staticConstant / 4) +
    (2 * ((shellConstant + 5/2) / P^3) + 12*δ * (L * (staticConstant / 4)) +
      6 * modulationRate P R d A δ) / η +
    (P^2 * A + 2 * shellConstant / P^3)

theorem Ground.kinetic_character_bound (h : Ground b ψ) (hl : 1 ≤ b.side)
    (hP : 1 ≤ P) (hd : driftScale P^4 ≤ b.density) (hR : 0 < R)
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 ≤ L) (hc : ChordBound b.side r L) :
    |2 * (kineticCos b.side ψ r - referenceCos b.side r) / b.volume| ≤
      kineticCost P R b.density (chargeError b ψ) δ η L := by
  have hp := zero_lt_one.trans_le hP
  have hd' := scale_hd (driftScale_one hP) hd
  obtain ⟨G,hG⟩ := h.1.real_wave
  have ht := uniform_kinetic h hd'
  have hm := h.modulated_bound hG hl hd' (active_radius b P) hp (by simp) hR hδ r
  have hs := hm.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ((div_le_iff₀' b.vol_pos).mp (h.gradient_rate hl hP hd))
      zero_le_two)
    (mul_le_mul_of_nonneg_left ((hG.translation_le h.1 hc).trans
      (mul_le_mul_of_nonneg_left ht hL)) (by positivity : 0 ≤ 12*δ))) le_rfl)
  have hh := (h.modulated_signal (activeModes b P) (screening b.side) hη r).trans
    (add_le_add (mul_le_mul_of_nonneg_left ht hη.le) (div_le_div_of_nonneg_right hs hη.le))
  rw [abs_div,abs_of_pos b.vol_pos,div_le_iff₀ b.vol_pos,mul_sub]
  exact (abs_sub_le _ _ _).trans ((add_le_add hh (h.cos_reference hp r)).trans_eq
    (by unfold kineticCost;ring))

end CoulombBEC
