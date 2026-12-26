module

public import CoulombBEC.ScalarTransfer

/-!
# Local information on the two faces needed by the comparison lemma
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Turn

variable {A : Type} {N : ℕ}

variable [Fintype A]

structure Panel (R : Family N A → Prop) (u v : A → ℝ) (f : Family N A → ℝ)
    (M L e : ℝ) : Prop where
  clamp : Clamp R u v M
  normU : (𝔼 x,u x) = 1
  normV : (𝔼 x,v x) = 1
  perm : ∀ (σ : Equiv.Perm (Fin N)) Y, R (Y ∘ σ) ↔ R Y
  small : kappa N u ≤ e
  atom : kappa N u ≤ 1
  localU : square (shift u u (restrict R f) - restrict R f) ≤ e
  localV : square (shift v v (restrict R f) - restrict R f) ≤ e
  intra : localVar u f + localVar v f ≤ L
  tail : excluded R u f + excluded R v f ≤ e

variable {u v : A → ℝ} {R : Family N A → Prop} {M ε L e T : ℝ} {f : Family N A → ℝ}
    {a : Twins N A} {c d : Tags N A}

theorem Panel.pair [Nonempty A] (P : Panel R u v f M L e)
    (B : Bill R u v M (restrict R f) c a d) {p D : ℝ}
    (hp : 1/2 ≤ p) (he : invoice u (restrict R f) d ≤ T)
    (ha : deposited u (restrict R f) a ≤ M*(32*D+2*T))
    (hd : 0 ≤ D) (hD : 128*M*D ≤ e) (hε : 0 < ε) (h : payment M ε e T L) :
    bracket (restrict R f) ((p^2)⁻¹ • double u v (marks (restrict R f) a)) ≤
      4*e + 16*ε*M*gap u v f := by
  have hj := P.clamp.toCut.jump_le f
  rw [jump_id P.normU P.normV f,add_assoc] at hj
  exact pair_estimate h hD ((kappa_nn ..).trans P.small)
    (B.pair_scaled hp he hd hε (hj.trans (add_le_add le_rfl P.intra)) ha)

end Turn

end CoulombBEC
