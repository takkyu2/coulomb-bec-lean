module

public import CoulombBEC.CoulombSquare

/-!
# Overlap accounting for the products of single-particle masses
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {α : Type} [DecidableEq α] {S A B : Finset α} {P Q Z D l : α → ℝ}

theorem product_on_union (h : S = A ∪ B) (hD : ∀ i ∈ S, 0 ≤ D i)
    (hP : ∀ i ∈ S, 0 ≤ P i) (hQ : ∀ i ∈ S, 0 ≤ Q i)
    (hp : ∀ i ∈ S, i ∉ A → P i = D i)
    (hq : ∀ i ∈ S, i ∉ B → Q i = D i)
    (hl : ∀ i ∈ S, P i * Q i ≤ exp (l i) * (D i * Z i)) :
    (∏ i ∈ S, D i) * (∏ i ∈ A, P i) * (∏ i ∈ B, Q i) ≤
      exp (∑ i ∈ S, l i) * ((∏ i ∈ A, D i) * (∏ i ∈ B, D i) * (∏ i ∈ S, Z i)) := by
  have he (i : α) (hi : i ∈ S) :
      D i * (if i ∈ A then P i else 1) * (if i ∈ B then Q i else 1) ≤
      exp (l i) * ((if i ∈ A then D i else 1) * (if i ∈ B then D i else 1) * Z i) := by
    have hr := hl i hi
    by_cases ha : i ∈ A
    · by_cases hb : i ∈ B
      · simp only [ha,hb,↓reduceIte]
        convert mul_le_mul_of_nonneg_left hr (hD i hi) using 1 <;> ring
      rw [hq i hi hb] at hr
      simp only [ha,hb,↓reduceIte,mul_one]
      rw [mul_comm (D i) (P i)]
      exact hr
    have hb : i ∈ B := (mem_union.mp (h ▸ hi)).resolve_left ha
    rw [hp i hi ha] at hr
    simpa only [ha,hb,↓reduceIte,mul_one,one_mul] using hr
  have hu := prod_le_prod₀ (s:=S) (fun i hi ↦ mul_nonneg (mul_nonneg (hD _ hi)
    (ite_nonneg (hP _ hi) zero_le_one)) (ite_nonneg (hQ _ hi) zero_le_one)) he
  have hA : S ∩ A = A := inter_eq_right.mpr (by rw [h]; exact subset_union_left)
  have hB : S ∩ B = B := inter_eq_right.mpr (by rw [h]; exact subset_union_right)
  have hh (f : α → ℝ) (t : Finset α) :
      (∏ i ∈ S, if i ∈ t then f i else 1) = ∏ i ∈ S ∩ t, f i := by
    rw [← prod_filter]
    congr 1
  simpa only [prod_mul_distrib,hh,hA,hB,exp_sum] using hu

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {p : SelectionPair (Fin b.N)} {D P Q Z : j.BridgeData}

def BridgeData.tag (P : j.BridgeData) (i : Fin b.N) := 𝔼 a, P.law i a

theorem Four.match_tags (h : Four T p D P Q Z)
    (hs : p.alone = p.first.alone ∪ p.second.alone)
    (hp : ∀ i ∈ p.alone, i ∉ p.first.alone → P.tag i = D.tag i)
    (hq : ∀ i ∈ p.alone, i ∉ p.second.alone → Q.tag i = D.tag i)
    {l : Fin b.N → ℝ} (hl : ∀ i ∈ p.alone,
      P.tag i * Q.tag i ≤ exp (l i) * (D.tag i * Z.tag i)) :
    D.matchedMass P Q Z p (∑ i ∈ p.alone, l i) := by
  have ht (i) (hi : i ∈ p.alone) : i ∈ p.all := p.whole.symm ▸ mem_union_right _ hi
  have hP : j.Confined T p.all P.law := p.side₁.symm ▸ h.changed₁.active
  have hQ : j.Confined T p.all Q.law := p.side₂.symm ▸ h.changed₂.active
  exact product_on_union hs
    (fun i hi ↦ Finset.expect_nonneg fun a _ ↦ (h.proposed.special i hi).nn a)
    (fun i hi ↦ Finset.expect_nonneg fun a _ ↦ (hP i (ht i hi) a).1)
    (fun i hi ↦ Finset.expect_nonneg fun a _ ↦ (hQ i (ht i hi) a).1) hp hq hl

end PathGrid

end CoulombBEC
