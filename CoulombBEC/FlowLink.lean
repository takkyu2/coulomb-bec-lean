module

public import CoulombBEC.FlowIncidence
public import CoulombBEC.ForceLaw

/-!
# Summed difference estimates for the two endpoints of a force
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

def StrainJet.link {N : ℕ} {ℓ : ℝ} (v : StrainJet ℓ N) (X : Torus N) (a c : Axis N) :=
  v.d a c X + 2 * v.d c a X

def mixing (b : Box) (R ε : ℝ) (X : Torus b.N) :=
  contactMix b.side X (nearSet b.side (ε/2) R X)

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem value_scaled (hp : p ≠ 0) (X : Torus b.N) (hn : k ≠ l) (c : Three) :
    ‖(closeJet b R ε p h).val (k,c) X‖ ≤ 1536 * flowScale b p * sep b.side k l X^2 := by
  rw [closeJet,h.local_pairs.val_near]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ he ↦ h.incident_value hp he hn c).trans ?_)
  rw [← sum_mul,← mul_sum,mul_comm (1536:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((nearSet_family _ _ _ _).column k) (flowScale_pos b hp).le) (sq_nonneg _)

theorem transpose_scaled (hp : p ≠ 0) (X : Torus b.N) (hn : k ≠ l) (a : Axis b.N) (c : Three) :
    ‖(closeJet b R ε p h).d (k,c) a X‖ ≤
      flowScale b p * mixing b R ε X a.1 k * sep b.side k l X := by
  rw [closeJet,h.local_pairs.d_near]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ he ↦
    h.incident_transpose hp he hn a c).trans_eq ?_)
  rw [← sum_mul,← mul_sum]
  rfl

theorem direct_scaled (hp : p ≠ 0) (X : Torus b.N) (hn : k ≠ l) (a : Axis b.N) (c : Three) :
    ‖(closeJet b R ε p h).d a (k,c) X - (closeJet b R ε p h).d a (l,c) X‖ ≤
      192 * flowScale b p * (mixing b R ε X a.1 k + mixing b R ε X a.1 l) * sep b.side k l X := by
  rw [closeJet,h.local_pairs.d_near,h.local_pairs.d_near,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun _ he ↦ h.incident_direct hp he hn a c).trans_eq ?_)
  rw [← sum_mul,← mul_sum]
  simp only [mixing,contactMix,mul_add,sum_add_distrib]

theorem link_difference (hp : p ≠ 0) (X : Torus b.N) (hn : k ≠ l) (a : Axis b.N) (c : Three) :
    ‖(closeJet b R ε p h).link X a (k,c) - (closeJet b R ε p h).link X a (l,c)‖ ≤
      194 * flowScale b p * (mixing b R ε X a.1 k + mixing b R ε X a.1 l) * sep b.side k l X := by
  have hv := h.transpose_scaled hp X hn.symm a c
  rw [sep_swap b.side k l X] at hv
  rw [StrainJet.link,StrainJet.link,add_sub_add_comm,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  exact (add_le_add (h.direct_scaled hp X hn a c) (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (h.transpose_scaled hp X hn a c) hv))
      zero_le_two)).trans_eq (by ring)

end SmallBand

end CoulombBEC
