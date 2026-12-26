module

public import CoulombBEC.PairClock
public import CoulombBEC.WalkMass

/-!
# A one-particle certificate for every additional Coulomb opponent
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T B A M C : ℝ} {j : PathGrid b τ}
    {g : j.Track → ℝ} {F : j.Background} {a : j.Vertex}

structure Credit (j : PathGrid b τ) (T : ℝ) (g : j.Track → ℝ) (C : ℝ) : Prop where
  nn : ∀ x, 0 ≤ g x
  narrow : ∀ x, g x ≠ 0 → j.trapped T x
  incoming : ∀ o p y, (𝔼 x, g x * j.impact o p x y) ≤ C * (𝔼 x, g x)

theorem Fine.credit (h : j.Fine M) (hl : 1 < b.side/2)
    (hτ : 0 < τ) (ht : τ ≤ 1) (hu : τ ≤ tubeTime) (hb : 1 ≤ B) (hw : B/8 ≤ T)
    (hy : siteRadius b.side (meshSite a) ≤ B/128) (hf : j.Budget B F A)
    (hv : tiltPrice B τ A ≤ M) :
    j.Credit T (j.tubeLaw B a F) (opponentCost B τ (tiltPrice B τ A)) := by
  refine ⟨j.tubeLaw_nn hτ B a F,fun x hx ↦ ?_,fun o p y ↦ ?_⟩
  · have hh : j.activeTrack B x := by
      by_contra hn
      exact hx (by simp [tubeLaw,tubeBase,hn])
    exact hh.trapped (zero_lt_one.trans_le hb) hw
  exact h.tilt_green hl hτ ht hu hb hy hf hv fun k ↦ p + j.tagPosition y k - o

theorem Credit.pair (hg : j.Credit T g C) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hl : 1 < b.side/2)
    (ht : 1 ≤ T) (hr : 0 < j.cap) (hu : j.cap ≤ 1) (o p u v : j.Vertex)
    {y : j.Track} (hy : j.trapped T y) :
    (𝔼 x, g x * j.costPair o p u v x y) ≤
      (j.edgeFloor T o p u v + j.touch T o p * C) * (𝔼 x, g x) := by
  have hh (x : j.Track) : g x * j.costPair o p u v x y ≤
      j.edgeFloor T o p u v * g x + j.touch T o p * (g x * j.impact o p x y) := by
    by_cases hx : g x = 0
    · simp [hx]
    refine (mul_le_mul_of_nonneg_left (((hg.narrow x hx).action hy hτ hτ' hl ht hr hu o p u v).2)
      (hg.nn x)).trans_eq ?_
    ring
  refine (expect_le_expect (fun x _ ↦ hh x)).trans ?_
  rw [expect_add_distrib,← mul_expect,← mul_expect,add_mul,mul_assoc (j.touch ..)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hg.incoming o p y) (flag_nn _))

end PathGrid

end CoulombBEC
