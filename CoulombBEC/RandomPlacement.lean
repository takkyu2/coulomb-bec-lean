module

public import CoulombBEC.AveragePlacement

/-!
# Ground-state cost of moving labels with position-dependent probabilities
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {b : Box} {ι : Type} [Fintype ι] {L : ι → Site → ℂ} {U : Site → ℝ}
    {p : Fin b.N → Option ι → ℝ} {a : Fin b.N → Option ι}
    {s : Finset (Fin b.N)} {k : Fin b.N} {E c : ℝ}
variable {A : Fin b.N → Option ι → Torus b.N → ℝ}

def choiceLaw {N : ℕ} (A : Fin N → Option ι → Torus N → ℝ) (X : Torus N)
    (i : Fin N) (v : Option ι) := A i v X ^ 2

def placing (b : Box) (c : ℝ) (L : ι → Site → ℂ) (U : Site → ℝ)
    (A : Fin b.N → Option ι → Torus b.N → ℝ) (X : Torus b.N) :=
  (∑ i, selectionCost b.side (A i) X) + placementPrice b c L U X (choiceLaw A X)

theorem TestFloor.random_place (h : TestFloor b.side E (pairPotential b U))
    (hL : ∀ r, SiteTrial b.side c (L r)) (hu : Integrable U volume)
    (he : ∀ z, U (-z) = U z) (ha : ∀ i, SmoothChoice b.side (A i)) :
    TestFloor b.side E (placing b c L U A) := by
  classical
  let R (s : Finset (Fin b.N)) (a : Fin b.N → Option ι) (X : Torus b.N) :=
    (∑ i ∈ s, selectionCost b.side (A i) X) +
      placementPrice b c L U X (mixedLaw (choiceLaw A X) s a)
  suffices hs : ∀ s a, TestFloor b.side E (R s a) by
    have ht : R univ (fun _ ↦ none) = placing b c L U A := by
      funext X
      have heq : mixedLaw (choiceLaw A X) univ (fun _ ↦ none) = choiceLaw A X := by
        funext i v
        simp [mixedLaw]
      simp only [R,heq,placing]
    rw [← ht]
    exact hs _ _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a
    simp only [R,sum_empty,zero_add,price_empty]
    exact (h.placed hL hu he a).offset b.side_pos
  | @insert k s hk ih =>
    intro a
    have ht := (ha k).mix (H:=fun r ↦ R s (Function.update a k r))
      b.side_pos (fun r ↦ ih _)
    have hg : R (insert k s) a = fun X ↦ selectionCost b.side (A k) X +
        blend (A k) (fun r ↦ R s (Function.update a k r)) X := by
      funext X
      have hp : ∑ r, choiceLaw A X k r = 1 := (ha k).total X
      simp only [R,sum_insert hk,blend,add_mul,sum_add_distrib,← mul_sum,
        (ha k).total,mul_one,add_assoc]
      exact congrArg (fun z ↦ selectionCost b.side (A k) X +
        ((∑ i ∈ s, selectionCost b.side (A i) X) + z))
          (price_step (a:=a) (c:=c) (L:=L) (U:=U) (p:=choiceLaw A X) hk hp X).symm
    rw [hg]
    exact ht

end CoulombBEC
