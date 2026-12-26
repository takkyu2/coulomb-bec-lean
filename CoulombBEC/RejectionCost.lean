module

public import CoulombBEC.RecordSeries

/-!
# One-excursion estimate for rejection at the end planes and at the vertical cutoff
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof.Pair

variable {n : ℕ} [NeZero n] {b : Box} {τ e c a : ℝ} {j : PathGrid b τ}
    {A : Pair n j.Path} {J : ZMod n → ℝ}

omit [NeZero n] in
theorem Rare.single (h : A.Rare e c) (hv : j.Valid e) (hτ : 0 < τ)
    (hc : a + 8 ≤ c) {x : Node n} (hx : 0 < x.2) :
    j.chance e (fun y ↦ A.traceAt y x) ≤ exp (-(a+3)*x.2) := by
  have hp : Packed {x} := by simp [Packed]
  have he := h.trace hv hτ hp (singleton_nonempty x) (by simpa using hx)
  have hn : A.noted {x} = fun y ↦ A.traceAt y x := by
    funext y
    simp [noted]
  rw [hn,weight,sum_singleton] at he
  exact he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

theorem Rare.rejection (h : A.Rare e c) (hv : j.Valid e) (hτ : 0 < τ)
    (ha : 0 ≤ a) (hc : a + 8 ≤ c) (hj : ∀ i, 0 ≤ J i)
    {P : j.Path → Prop} (hp : ∀ y, P y → ∃ i, A.exceptional J y i) :
    j.chance e P ≤ 2 * exp (-a) * ∑ i, J i := by
  let V := sites J A.t
  let G := fun (x : ↥V) y ↦ A.traceAt y x.val
  have he (y : j.Path) (hy : P y) : ∃ x, G x y := by
    obtain ⟨i,hi⟩ := hp y hy
    obtain ⟨u,hs⟩ := A.where_high y i hi.1
    refine ⟨⟨(i,u),at_site.mpr ⟨A.bounded y _ hs,hi.1.trans_le hs.1,?_⟩⟩,hs⟩
    exact hi.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs.1) _) (hj i))
  refine (hv.union hτ P G he).trans ?_
  have ht : (∑ x : ↥V, exp (-(a+3) * x.val.2)) =
      ∑ x ∈ V, exp (-(a+3) * x.2) := sum_attach V (fun x ↦ exp (-(a+3) * x.2))
  refine le_trans (sum_le_sum (fun x _ ↦ h.single hv hτ hc
      (at_site.mp x.property).2.1)) (ht.le.trans (sites_sum ha hj _))

end Roof.Pair

end CoulombBEC
