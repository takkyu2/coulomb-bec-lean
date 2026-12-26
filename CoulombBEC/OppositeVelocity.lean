module

public import CoulombBEC.DiagonalBudget

/-!
# Cancellation of opposite velocities in a tested fixed Cartesian component
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

open Real

variable {b : Box} {p : Wave} {R ε : ℝ} {i j : Fin b.N} {X : Torus b.N}
variable {k l : Fin b.N} {e : Fin b.N × Fin b.N}

theorem close_paired (b : Box) (R ε : ℝ) (p : Wave) (e : Fin b.N × Fin b.N)
    (X : Torus b.N) (c : Three) (G : Fin b.N → ℂ) :
    ∑ j, closeFlow b R ε p e (j,c) X * G j =
      flowPart b R ε p e.1 e.2 c X * (G e.1 - G e.2) := by
  simp [closeFlow,opposite,pairSign,apply_ite Complex.ofReal,sub_mul,ite_mul,sum_sub_distrib,mul_sub]

namespace SmallBand
variable (h : SmallBand b.side R ε p)
include h

theorem test_velocity (X : Torus b.N) (c : Three) (G : Fin b.N → ℂ) :
    ∑ j, (closeJet b R ε p h).val (j,c) X * G j =
      ∑ e ∈ nearSet b.side (ε/2) R X, flowPart b R ε p e.1 e.2 c X * (G e.1 - G e.2) := by
  simp only [closeJet,h.local_pairs.val_near,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e _ ↦ close_paired _ _ _ _ _ _ _ _

theorem part_bound (hp : p ≠ 0) (he : e ∈ nearSet b.side (ε/2) R X) (c : Three) :
    ‖flowPart b R ε p e.1 e.2 c X‖ ≤ flowScale b p * R^2 := by
  obtain ⟨ha,hb⟩ := nearSet_family _ _ _ _ e he
  have hu := (h.local_pairs.estimates X e he ha.pos).value (e.1,c)
  simp only [closeFlow,opposite,pairSign,ite_true,ite_eq_right ha.ne,sub_zero,Complex.ofReal_one,
    one_smul,influence,reach_root,one_pow,mul_one] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.pos.le hb 2) (flowScale_pos b hp).le)

end SmallBand

end CoulombBEC
