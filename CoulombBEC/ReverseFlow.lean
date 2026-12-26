module

public import CoulombBEC.RelayScore

/-!
# Information about the three systems of tracks that remains after integrating the start
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ e T L : ℝ} {j : PathGrid b τ} {P : j.Pairing}
    {S : Finset (Fin b.N)} {t : Finset Space} {y z u : j.Tracks}
    {W V B : j.Tracks → ℝ}

def fromPoint (P : j.Pairing) (X : j.Point) : j.Pairing := {P with old := X}

structure Spliced (P : j.Pairing) (S : Finset (Fin b.N)) (y z u : j.Tracks) : Prop where
  first : ∀ i ∈ P.one.labels, j.activeTrack 1 (y i)
  second : ∀ i ∈ P.two.labels, j.activeTrack 1 (z i)
  back : ∀ i ∈ P.labels, i ∉ P.one.affected P.two → j.activeTrack 1 (u i)
  outside₁ : ∀ i ∉ P.labels, y i = u i
  outside₂ : ∀ i ∉ P.labels, z i = u i
  kept₁ : ∀ i ∈ P.one.labels \ S, u i = y i
  kept₂ : ∀ i ∈ P.two.labels \ S, u i = z i

theorem Undo.spliced (h : P.Undo S e y z u) : P.Spliced S y z u := by
  refine ⟨?_,?_,?_,h.outside₁,h.outside₂,h.kept₁,h.kept₂⟩
  · intro i hi
    simpa only [Pairing.first,change,hi,↓reduceIte] using Layout.active h.first hi
  · intro i hi
    simpa only [Pairing.second,change,hi,↓reduceIte] using Layout.active h.second hi
  intro i hi hn
  simpa only [reverse,hn,↓reduceIte] using Layout.active h.back hi

theorem fromPoint_cost (P : j.Pairing) (X : j.Point) (hs : S ⊆ P.labels) :
    (P.fromPoint X).cost hs t T L u = P.cost hs t T L u := by
  simp only [cost,Transfer.loss,BridgeData.priceSquare,BridgeData.oneLoss,BridgeData.bothLoss,
    Transfer.adjust,Layout.data,Transfer.collisionPrice,setup,fromPoint,proposal,first,second,
    change,reverse,Layout.allow,rate]
  rfl

theorem Contacts.mixed (h : P.Contacts S T)
    (hj : j.Prepared t P.wide T (movementPrice P.wide L))
    (hp : P.Steps) (hl : P.Local T) (hm : P.Regulated t L)
    (hb : ∀ u, 0 ≤ B u)
    (hw : ∀ y z u, P.Spliced S y z u → W y ≠ 0 → V z ≠ 0 →
      exp (P.cost h.subset t T L u) * (W y * V z) ≤ B u) (e : ℝ) (X : j.Point) :
    (𝔼 x, j.pinnedPath e X P.base x *
      (j.pivot e P.base P.one P.a P.large W X x *
        j.pivot e P.base P.two P.c P.large V X x)) ≤
      𝔼 u, B u * (P.fromPoint X).reverse.withPins e P.labels u := by
  have h' : (P.fromPoint X).Contacts S T := ⟨h.subset,h.affected,h.cover⟩
  have hp' : (P.fromPoint X).Steps := ⟨hp.one,hp.two,hp.boundary⟩
  have hl' : (P.fromPoint X).Local T := ⟨hl.base,hl.first,hl.second⟩
  have hm' : (P.fromPoint X).Regulated t L := ⟨hm.base,hm.first,hm.second⟩
  simp_rw [← mul_assoc]
  refine h'.double (W:=W) (V:=V) (e:=e) hj hp' hl' hm' hb ?_
  intro y z u hu hW hV
  have he := P.fromPoint_cost (u:=u) (T:=T) (L:=L) (t:=t) X h.subset
  change exp ((P.fromPoint X).cost h.subset t T L u) * (W y * V z) ≤ B u
  rw [he]
  have g := hu.spliced
  exact hw y z u ⟨g.first,g.second,g.back,g.outside₁,g.outside₂,g.kept₁,g.kept₂⟩ hW hV

end PathGrid.Pairing

end CoulombBEC
