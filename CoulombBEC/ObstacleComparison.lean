module

public import CoulombBEC.DetourField

/-!
# Comparing the actual reverse-path obstacle field to the rules used for label selection
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace Roof.Screen

variable {b : Box} {τ : ℝ} {n : ℕ} {j : PathGrid b τ} {C : Screen n}
    {g : Gate} {Y Z : j.Point} {x : j.Tracks} {q : Bool → j.Tracks}
    {I : Finset (Fin b.N)} {p : Node n} {s : Bool}

def Few (C : Screen n) (g : Gate) (j : PathGrid b τ) (Y : j.Point)
    (x : j.Tracks) (q : Bool → j.Tracks) :=
  ∀ s p, C.active p → ∃ S : Finset (Fin b.N), S.card ≤ 2 ∧
    ∀ i ∈ j.binAt Y g.radius (C.center s p), i ∉ S → q s i = x i

theorem Few.imp (h : C.Few g j Y x q) (hg : g.Scale b)
    (hc : I.card ≤ 2) (he : j.Frozen I Z Y) (hp : (C.test g j Y).alarm q s p) :
    (C.real g j).alarm (bringHome Z x) s p := by
  obtain ⟨S,hs,hq⟩ := h _ _ hp.1
  exact ⟨hp.1,of_not_not fun hf ↦ hp.2 (hg.open_of_free hc he hs hq hf)⟩

theorem Few.lift (h : C.Few g j Y x q) (hg : g.Scale b)
    (hc : I.card ≤ 2) (he : j.Frozen I Z Y) (s : Bool) (i : ZMod n) :
    (C.test g j Y).top q s i ≤ (C.real g j).top (bringHome Z x) s i :=
  level_mono ((C.test g j Y).capped q s) ((C.real g j).capped (bringHome Z x) s)
    (fun _ hp ↦ h.imp hg hc he hp) i

theorem test_congr (h : ∀ i ∈ j.binAt Y g.radius (C.center s p), q s i = x i) :
    (C.test g j Y).alarm q s p ↔ (C.test g j Y).alarm (fun _ ↦ x) s p := by
  have he : j.supply (j.binAt Y g.radius (C.center s p)) (q s) =
      j.supply (j.binAt Y g.radius (C.center s p)) x := by
    unfold PathGrid.supply
    exact sum_congr rfl (fun i hi ↦ by rw [h i hi])
  refine and_congr_right fun _ ↦ not_congr ⟨fun ho ↦ ⟨ho.toEligible,ho.enough.trans_eq he⟩,
    fun ho ↦ ⟨ho.toEligible,ho.enough.trans_eq he.symm⟩⟩

theorem Few.compatible (h : C.Few g j Y x q) (hg : g.Scale b)
    (hc : I.card ≤ 2) (he : j.Frozen I Z Y) (W : ZMod n → Prop)
    (hx : ∀ i, 0 < (C.real g j).high (bringHome Z x) i → ¬W i →
      ∀ s k, k ≤ (C.real g j).high (bringHome Z x) i → C.active (i,k) →
      ∀ l ∈ j.binAt Y g.radius (C.center s (i,k)), q s l = x l) :
    (C.real g j).Compatible (bringHome Z x) (C.test g j Y) q
      ((C.test g j Y).alarm (fun _ ↦ x)) W := by
  constructor
  · exact fun s i ↦ (h.lift hg hc he s i).trans ((C.real g j).top_le _ s i)
  intro i hi hn s k hk
  by_cases ha : C.active (i,k)
  · exact test_congr (hx i hi hn s k hk ha)
  simp only [test,ha,false_and]

end Roof.Screen

end CoulombBEC
