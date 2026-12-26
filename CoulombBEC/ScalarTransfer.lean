module

public import CoulombBEC.NormalizedPayments
public import CoulombBEC.JumpTail

/-!
# Scalar closure with the edge jump absorbed before the volume limit
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

def payment (M ε e T L : ℝ) : Prop :=
  4*M*T ≤ e ∧ 32*M^3*T ≤ e ∧
  (8*M + 8*ε⁻¹*M)*T ≤ e ∧ 16*ε*M*L ≤ e ∧
  16*ε*M*recoverCost M ≤ 1/2

theorem pair_estimate {M ε T D e L G S : ℝ}
    (h : payment M ε e T L) (hD : 128*M*D ≤ e) (hn : 0 ≤ e)
    (hs : S ≤ 128*M*D + (8*M+8*ε⁻¹*M)*T + 16*ε*M*(G+L)) :
    S ≤ 4*e + 16*ε*M*G := by
  linarith only [hs,hD,hn,h.2.2.1,h.2.2.2.1]

theorem absorbed {M ε T e L G S : ℝ}
    (h : payment M ε e T L) (hg : 0 ≤ G) (hs : S ≤ recoverCost M * (4*e + 16*ε*M*G))
    (ht : G ≤ S + e) :
    G ≤ (8 * recoverCost M + 2) * e := by
  linarith only [hs,ht,mul_le_mul_of_nonneg_right h.2.2.2.2 hg]

variable {u v : A → ℝ} {R : Family N A → Prop} {M : ℝ}
    {f : Family N A → ℝ}

theorem lives_scale (hf : Lives R f) (a : ℝ) :
    Lives R (a • f) := fun Y h ↦ by rw [Pi.smul_apply,smul_eq_mul,hf Y h,mul_zero]

theorem boson_restrict (hf : Bosonic f)
    (hr : ∀ (σ : Equiv.Perm (Fin N)) Y, R (Y ∘ σ) ↔ R Y) : Bosonic (restrict R f) := by
  intro σ Y
  simp only [restrict,hr,hf σ]

end Turn

end CoulombBEC
