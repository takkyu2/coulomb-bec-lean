module

public import CoulombBEC.PowerTails

/-!
# Uniform longitudinal sums on arbitrary finite sets with an injective index
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace decay

variable {p : ℕ} {r : ℝ}

def signed (x i : ℕ) : Bool × ℕ := (decide (i < x),Nat.dist x i)

theorem signed_inj (x : ℕ) : Function.Injective (signed x) := by
  intro i k hk
  obtain ⟨ha,hb⟩ := Prod.mk.inj hk
  have he : i < x ↔ k < x := by simpa using ha
  unfold Nat.dist at hb
  omega

theorem row {α : Type} {s : Finset α} {l : α → ℕ}
    (hl : Set.InjOn l ↑s) (hp : 1 ≤ p) (hr : 0 ≤ r) (x : ℕ) :
    (∑ i ∈ s, decay (p+1) (r+Nat.dist x (l i))) ≤ 4 * decay p r := by
  let d := s.sup (fun i ↦ Nat.dist x (l i)) + 1
  let t := (univ : Finset Bool) ×ˢ range d
  have h : (∑ i ∈ s, decay (p+1) (r+Nat.dist x (l i))) ≤
      ∑ z ∈ t, decay (p+1) (r+z.2) := by
    refine sum_le_sum_of_injOn (signed x ∘ l) (fun _ hi _ hk e ↦ hl hi hk (signed_inj x e)) ?_
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ (pos _ (by positivity)).le)
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_univ _,mem_range.mpr
      (Nat.lt_succ_of_le (le_sup (f:=fun i ↦ Nat.dist x (l i)) hi))⟩
  unfold t at h
  simp only [sum_product,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at h
  linarith only [h,segment hp hr d]

theorem row_scale {α : Type} {s : Finset α} {l : α → ℕ} {f : α → ℝ}
    (hl : Set.InjOn l ↑s) (hp : 1 ≤ p) (hr : 0 ≤ r) (x : ℕ)
    (A : ℝ) (ha : 0 ≤ A) (hf : ∀ i ∈ s, 0 ≤ f i)
    (he : ∀ i ∈ s, 1+(r+Nat.dist x (l i)) ≤ A*(1+f i)) :
    (∑ i ∈ s, decay (p+1) (f i)) ≤ A^(p+1) * (4*decay p r) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (row hl hp hr x) (pow_nonneg ha _))
  rw [mul_sum]
  exact sum_le_sum fun i hi ↦ scale _ (by positivity) (hf i hi) (he i hi)

end decay

end CoulombBEC
