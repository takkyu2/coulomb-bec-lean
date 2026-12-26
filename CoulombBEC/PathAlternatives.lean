module

public import CoulombBEC.PathEvents
public import CoulombBEC.RareAlternatives

/-!
# Combining improbable witnesses for discrete paths
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {b : Box} {τ E c d : ℝ} {j : PathGrid b τ}
    {Q I : Type} [Fintype Q] [Fintype I]

theorem PathGrid.Valid.rare [Nonempty I] [Nonempty Q] (h : j.Valid E) (hτ : 0 < τ)
    (hc : 0 < c) (hd : witnessScale (Fintype.card I) c ≤ d)
    (B : Q → I → j.Path → Prop) (D : j.Path → Prop) (he : ∀ x, D x → ∀ q, ∃ i, B q i x)
    (ht : ∀ (i : I) (s : Finset Q), s.Nonempty →
      j.chance E (fun x ↦ ∀ q ∈ s, B q i x) ≤ Real.exp (-(c*d*s.card))) :
    j.chance E D ≤ Real.exp (-(witnessRate (Fintype.card I) c*d*Fintype.card Q)) := by
  classical
  let W := fun f : Q → I ↦ fun x ↦ ∀ q, B q (f q) x
  let n := Fintype.card I
  let k := Fintype.card Q
  let r := witnessRate n c
  have hn : 0 < n := Fintype.card_pos
  have hk : 0 < k := Fintype.card_pos
  have hr : 0 < r := witnessRate_pos hn hc
  have h₀ := (witnessScale_pos hn hc).trans_le hd
  have hW (f : Q → I) : j.chance E (W f) ≤ Real.exp (-(2*r*d*k)) := by
    obtain ⟨i,hj⟩ := many_same f
    let s := univ.filter fun q ↦ f q = i
    have hs : s.Nonempty := by
      apply card_pos.mp
      by_contra! h
      have hh : k ≤ n * s.card := hj
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at hh
      omega
    refine (h.subset hτ (P:=W f) (Q:=fun x ↦ ∀ q ∈ s, B q i x) (by
      intro x hx q hq
      rw [← (mem_filter.mp hq).2]
      exact hx q)).trans ((ht i s hs).trans ?_)
    exact Real.exp_le_exp.mpr (neg_le_neg (witness_multiple hn hc h₀ hj))
  have hu : ∀ x, D x → ∃ f, W f x := by
    intro x hx
    choose f hf using he x hx
    exact ⟨f,hf⟩
  refine (h.union hτ D W hu).trans
    ((sum_le_sum fun f _ ↦ hW f).trans ?_)
  rw [sum_const,card_univ,Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow]
  have h₁ : (n:ℝ) ≤ Real.exp (r*d) := by
    have hv : (n:ℝ) ≤ d*r := (div_le_iff₀ hr).mp hd
    linarith only [hv,Real.add_one_le_exp (r*d)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ k)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  change _ = Real.exp (-(r*d*k))
  congr 1
  ring

end CoulombBEC
