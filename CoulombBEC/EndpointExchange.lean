module

public import CoulombBEC.TransferPayment

/-!
# Sufficient conditions on endpoint assignments, separated from the bridge estimates
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T K M R : ℝ} {j : PathGrid b τ} {t : Finset Space}
    {E : j.Exterior} {D P Q Z : j.Layout} {r : j.Path} {S I J : Finset (Fin b.N)}
    {p : SelectionPair (Fin b.N)}

def Layout.separated (L : j.Layout) (T : ℝ) (I J : Finset (Fin b.N)) :=
  ∀ i ∈ I, ∀ k ∈ J, j.touch T (L.terminal i) (L.terminal k) = 0

structure Cuts (p : SelectionPair (Fin b.N)) : Prop where
  left : Groups p.first.fixed p.first.kept p.first.alone
  right : Groups p.second.fixed p.second.kept p.second.alone
  full : Groups p.first.kept p.second.kept p.alone
  singles : p.alone = p.first.alone ∪ p.second.alone
  outside₁ : ∀ i ∈ p.alone, i ∉ p.first.alone → i ∈ p.first.fixed
  outside₂ : ∀ i ∈ p.alone, i ∉ p.second.alone → i ∈ p.second.fixed

structure Exchange (p : SelectionPair (Fin b.N)) (S : Finset (Fin b.N)) (D P Q Z : j.Layout) :
    Prop where
  fixed₁ : ∀ i ∈ p.first.fixed, P.coincides D i
  fixed₂ : ∀ i ∈ p.second.fixed, Q.coincides D i
  kept₁ : ∀ i ∈ p.first.kept, P.coincides Z i
  kept₂ : ∀ i ∈ p.second.kept, Q.coincides Z i
  inside : S ⊆ p.alone
  others : ∀ i ∈ p.alone, i ∉ S → (P.coincides D i ∧ Q.coincides Z i) ∨
    (P.coincides Z i ∧ Q.coincides D i)
  balance : ∀ G : Site → ℝ, (∑ i ∈ S, (G (P.origin i)+G (Q.origin i))) =
    ∑ i ∈ S, (G (D.origin i)+G (Z.origin i))

structure Separated (p : SelectionPair (Fin b.N)) (D P Q Z : j.Layout) (T : ℝ) : Prop where
  d₁ : D.separated T p.first.fixed p.first.kept
  d₂ : D.separated T p.second.fixed p.second.kept
  d : D.separated T p.first.kept p.second.kept
  p₁ : P.separated T p.first.fixed p.first.kept
  p₂ : Q.separated T p.second.fixed p.second.kept
  z : Z.separated T p.first.kept p.second.kept

theorem Exchange.shift (h : Exchange p S D P Q Z) (E : j.Exterior) :
    (∑ i ∈ S, (P.shift E i + Q.shift E i)) = ∑ i ∈ S, (D.shift E i + Z.shift E i) := by
  have he := h.balance (j.fullBill E.labels E.path E.base)
  simp only [Layout.shift,displacement,sum_add_distrib,sum_sub_distrib] at he ⊢
  linarith only [he]

theorem Layout.same_tag {i : Fin b.N} (h : P.coincides D i) (E : j.Exterior)
    (C C' : Fin b.N → ℝ) : (P.data E C).tag i = (D.data E C').tag i := by
  simp only [BridgeData.tag,data,P.shared E h]

theorem Exchange.tags (h : Exchange p S D P Q Z) (E : j.Exterior)
    (c c₁ c₂ c₃ : Fin b.N → ℝ) {i : Fin b.N} (hi : i ∈ p.alone) (he : i ∉ S) :
    (P.data E c₁).tag i * (Q.data E c₂).tag i = (D.data E c).tag i * (Z.data E c₃).tag i := by
  rcases h.others _ hi he with hx | hx
  · rw [Layout.same_tag hx.1 E _ c,Layout.same_tag hx.2 E _ c₃]
  rw [Layout.same_tag hx.1 E _ c₃,Layout.same_tag hx.2 E _ c,mul_comm]

end PathGrid

end CoulombBEC
