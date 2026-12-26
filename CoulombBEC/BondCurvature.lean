module

public import CoulombBEC.BondSum
public import CoulombBEC.FlowLink

/-!
# The Hessian contracts with the relative velocity of a pair
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}
variable {B : BondArray N}

theorem SymmetricForce.curvature (h : SymmetricForce ℓ B) (C : ℂ) (X : Torus N)
    (v : StrainJet ℓ N) (a : Axis N) :
    v.curvature (bondForce C B) a X =
      C * ∑ j ∈ univ.erase a.1, ∑ c : Three,
        (v.val (a.1,c) X - v.val (j,c) X) * pD ℓ a (B a.1 j c) X := by
  let u (e : Fin N × Fin N) :=
    ∑ c : Three, v.val (e.1,c) X * pD ℓ a (B e.1 e.2 c) X
  have he : v.curvature (bondForce C B) a X = C * ∑ e ∈ pairSet N, u e := by
    rw [StrainJet.curvature,Finset.sum_apply,Fintype.sum_prod_type,pairSet_sum,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [u,h.derivative,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun c _ ↦ by ring
  rw [he,pairSet_endpoints u a.1]
  congr 1
  have hz (e) (he : e ∈ pairSet N) :
      (if a.1 ∈ spectators e.1 e.2 then u e else 0) = 0 := by
    split
    · refine sum_eq_zero fun c _ ↦ ?_
      rw [(h.1 _ _ c).sign (mem_filter.mp he).2 ℓ a,pairSign_zero ‹_›,Complex.ofReal_zero,
        zero_smul,Pi.zero_apply,mul_zero]
    rfl
  rw [sum_eq_zero hz,add_zero]
  refine sum_congr rfl fun j hj ↦ ?_
  unfold u
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  have hh : pD ℓ a (B j a.1 c) = -pD ℓ a (B a.1 j c) := by
    have hd := (h.2.2 (ne_of_mem_erase hj).symm c a).smul (-1)
    rw [h.2.1 (ne_of_mem_erase hj).symm,← neg_one_smul ℂ (B a.1 j c),hd.pD_eq,neg_one_smul]
  rw [hh,Pi.neg_apply,sub_mul,mul_neg,sub_eq_add_neg]

def StrainJet.linking (v : StrainJet ℓ N) (F : VectorWave N) : VectorWave N :=
  v.direct F + (2:ℂ) • v.transposeAction F

theorem StrainJet.link_sum (v : StrainJet ℓ N) (F : VectorWave N) (a : Axis N) (X : Torus N) :
    v.linking F a X = ∑ c, v.link X a c * F c X := by
  simp only [linking,direct,transposeAction,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,
    Finset.sum_apply,smul_eq_mul,link,add_mul,sum_add_distrib,mul_assoc,mul_sum]

end CoulombBEC
