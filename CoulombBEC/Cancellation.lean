module

public import CoulombBEC.AnchorMass

/-!
# The common centering constants cancel under conservation of terminal positions
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}
    {p : SelectionPair (Fin b.N)} {D P Q Z : j.BridgeData}
    {S : Finset (Fin b.N)} {d l a a' c : Fin b.N → ℝ}

structure Rated (D : j.BridgeData) (S : Finset (Fin b.N)) (d l : Fin b.N → ℝ) : Prop where
  price : ∀ i ∈ S, RatioBand (D.tag i) (exp (d i) * b.volume) (l i)

theorem Four.cancellation (h : Four T p D P Q Z)
    (hs : p.alone = p.first.alone ∪ p.second.alone)
    (hp : ∀ i ∈ p.alone, i ∉ p.first.alone → P.tag i = D.tag i)
    (hq : ∀ i ∈ p.alone, i ∉ p.second.alone → Q.tag i = D.tag i)
    (he : S ⊆ p.alone)
    (hkeep : ∀ i ∈ p.alone, i ∉ S → P.tag i * Q.tag i = D.tag i * Z.tag i)
    {l₀ l₁ l₂ l₃ : Fin b.N → ℝ}
    (hd : Rated D S d l₀) (ha : Rated P S a l₁) (ha' : Rated Q S a' l₂)
    (hc : Rated Z S c l₃)
    (hbalance : (∑ i ∈ S, (a i + a' i)) = ∑ i ∈ S, (d i + c i)) :
    D.matchedMass P Q Z p (∑ i ∈ S, ((l₁ i + l₂ i)+(l₀ i + l₃ i))) := by
  classical
  let L := fun i ↦ if i ∈ S then
    (l₁ i + l₂ i)+(l₀ i + l₃ i) + (a i + a' i - (d i + c i)) else 0
  have hh : (∑ i ∈ p.alone, L i) = ∑ i ∈ S, ((l₁ i + l₂ i)+(l₀ i + l₃ i)) := by
    rw [← sum_subset he (fun i _ hi ↦ by simp [L,hi])]
    refine Eq.trans (sum_congr rfl (g:=fun i ↦ (l₁ i+l₂ i)+(l₀ i+l₃ i) +
      (a i+a' i-(d i+c i))) fun i hi ↦ by simp [L,hi]) ?_
    rw [sum_add_distrib,sum_sub_distrib,hbalance,sub_self,add_zero]
  rw [← hh]
  refine h.match_tags hs hp hq (l:=L) fun i hi ↦ ?_
  by_cases hx : i ∈ S
  · simp only [L,hx,↓reduceIte]
    exact (ha.price i hx).four (ha'.price i hx) (hd.price i hx) (hc.price i hx)
  simp [L,hx,hkeep i hi hx]

end PathGrid

end CoulombBEC
