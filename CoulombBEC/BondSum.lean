module

public import CoulombBEC.ForceLaw

/-!
# Forces from antisymmetric ordered pair contributions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ σ R ε : ℝ} {i j k l : Fin N} {X : Torus N} {p : Wave}

abbrev BondArray (N : ℕ) := Fin N → Fin N → Three → FieldFn N

def bondForce (C : ℂ) (B : BondArray N) : VectorWave N :=
  fun a ↦ C • ∑ j ∈ univ.erase a.1, B a.1 j a.2

def SymmetricForce (ℓ : ℝ) (B : BondArray N) :=
  (∀ i j c, PairLocal i j (B i j c)) ∧
  (∀ ⦃i j⦄, i ≠ j → ∀ c, B j i c = -B i j c) ∧
  (∀ ⦃i j⦄, i ≠ j → ∀ c a, AxisJet ℓ a (B i j c) (pD ℓ a (B i j c)))

variable {B : BondArray N}

theorem CutBand.bonds (h : CutBand ℓ R ε) (N : ℕ) :
    SymmetricForce ℓ (N:=N) (forceAxis ℓ R ε) :=
  ⟨axis_pair _ _ _,fun _ _ hn ↦ axis_swap ℓ R ε hn,
    fun _ _ _ _ _ ↦ (((h.smooth _ _).cplx.p _).jet h.side _)⟩

theorem SymmetricForce.force_smooth (h : SymmetricForce ℓ B) (C : ℂ) :
    ForceSmooth ℓ (bondForce C B) := by
  intro a c
  have hd := (AxisJet.sum (s:=univ.erase c.1) fun _ hj ↦
    h.2.2 (ne_of_mem_erase hj).symm c.2 a).smul C
  rw [bondForce,hd.pD_eq]
  exact hd

theorem SymmetricForce.paired (h : SymmetricForce ℓ B) (C : ℂ) (X : Torus N)
    (M : Axis N → ℂ) :
    ∑ a, M a * bondForce C B a X = C/2 *
      ∑ e ∈ pairSet N, ∑ c : Three, (M (e.1,c) - M (e.2,c)) * B e.1 e.2 c X := by
  let u (e : Fin N × Fin N) := ∑ c : Three, M (e.1,c) * B e.1 e.2 c X
  have he : ∑ a, M a * bondForce C B a X = C * ∑ e ∈ pairSet N, u e := by
    rw [Fintype.sum_prod_type,pairSet_sum,mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [u,bondForce,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun c _ ↦ by ring
  have hh (e) (he : e ∈ pairSet N) :
      (∑ c, (M (e.1,c) - M (e.2,c)) * B e.1 e.2 c X) = u e + u e.swap := by
    simp only [u,Prod.fst_swap,Prod.snd_swap,h.2.1 (mem_filter.mp he).2,Pi.neg_apply,
      add_mul,neg_mul,mul_neg,sum_add_distrib,sum_neg_distrib,sub_eq_add_neg]
  rw [he,sum_congr rfl hh,sum_add_distrib,pairSet_reverse]
  ring

theorem SymmetricForce.derivative (h : SymmetricForce ℓ B) (C : ℂ) (a c : Axis N) :
    pD ℓ a (bondForce C B c) = C • ∑ j ∈ univ.erase c.1, pD ℓ a (B c.1 j c.2) :=
  ((AxisJet.sum (s:=univ.erase c.1) fun _ hj ↦
    h.2.2 (ne_of_mem_erase hj).symm c.2 a).smul C).pD_eq

end CoulombBEC
