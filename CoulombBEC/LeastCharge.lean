module

public import CoulombBEC.BridgeTransfer

/-!
# The common comparison can be tested against a trajectory-dependent upper bound
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Transfer

variable {b : Box} {τ T K M R : ℝ} {j : PathGrid b τ} {t : Finset Space}
    {X : j.Transfer}

theorem adaptive (h : ∃ r, X.Managed t T K M R r)
    (W : j.Tracks → j.Tracks → j.Tracks → ℝ) (B : j.Tracks → ℝ)
    (hb : ∀ u, 0 ≤ B u)
    (hw : ∀ x y z u, X.proposal.onGroup X.env x ≠ 0 →
      X.first.onGroup X.env y ≠ 0 → X.second.onGroup X.env z ≠ 0 →
      X.reverse.onGroup X.env u ≠ 0 →
      (∀ i ∈ X.plan.first.kept ∪ X.plan.second.kept,
        u i = patch X.plan.first.kept z y i) → 0 < W x y z →
      ∃ r, X.Managed t T K M R r ∧ exp (X.loss t T R r) * W x y z ≤ B u) :
    (𝔼 x, X.proposal.onGroup X.env x *
      pairInsert X.plan.first.labels X.plan.second.labels
        (X.proposal.onGroup X.env) (X.first.onGroup X.env) (X.second.onGroup X.env) W x) ≤
    𝔼 u, B u * X.reverse.onGroup X.env u := by
  classical
  let s := univ.filter (X.Managed t T K M R)
  have hs : s.Nonempty := h.imp fun _ hr ↦ mem_filter.mpr ⟨mem_univ _,hr⟩
  obtain ⟨r,hr,he⟩ := exists_min_image s (X.loss t T R) hs
  have hm : X.Managed t T K M R r := (mem_filter.mp hr).2
  refine hm.square.transfer W B hb fun x y z u hx hy hz hu hf ↦ ?_
  rcases le_or_gt (W x y z) 0 with hn|hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hn).trans (hb u)
  obtain ⟨q,hq,hq'⟩ := hw x y z u hx hy hz hu hf hn
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (he q (mem_filter.mpr ⟨mem_univ _,hq⟩))) hn.le).trans hq'

end PathGrid.Transfer

end CoulombBEC
