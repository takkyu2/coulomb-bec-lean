module

public import CoulombBEC.ManagedMovement

/-!
# A square estimate for concrete permutations, including self intersections and a shared tag
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ e T L : ℝ} {j : PathGrid b τ} {P : j.Pairing}
    {S : Finset (Fin b.N)} {t : Finset Space} {W V B : j.Tracks → ℝ}

structure Undo (P : j.Pairing) (S : Finset (Fin b.N)) (e : ℝ) (y z u : j.Tracks) : Prop where
  first : P.first.withPins e P.one.labels y ≠ 0
  second : P.second.withPins e P.two.labels z ≠ 0
  back : P.reverse.withPins e P.labels u ≠ 0
  outside₁ : ∀ i ∉ P.labels, y i = u i
  outside₂ : ∀ i ∉ P.labels, z i = u i
  kept₁ : ∀ i ∈ P.one.labels \ S, u i = y i
  kept₂ : ∀ i ∈ P.two.labels \ S, u i = z i

def cost (P : j.Pairing) (hs : S ⊆ P.labels) (t : Finset Space) (T L : ℝ) (u : j.Tracks) :=
  (P.setup u hs).loss t T (P.rate T (movementPrice P.wide L)) (bringHome P.reverse.terminal u)

theorem cost_eq (P : j.Pairing) (hs : S ⊆ P.labels) (t : Finset Space) (T L : ℝ)
    (w u : j.Tracks) : (P.setup w hs).loss t T (P.rate T (movementPrice P.wide L))
      (bringHome P.reverse.terminal u) = P.cost hs t T L u := by
  simp only [cost,Transfer.loss,BridgeData.priceSquare,BridgeData.oneLoss,BridgeData.bothLoss,
    Transfer.adjust,Layout.data,Transfer.collisionPrice,setup]

theorem Contacts.fibre (h : P.Contacts S T)
    (hj : j.Prepared t P.wide T (movementPrice P.wide L))
    (hp : P.Steps) (hl : P.Local T) (hm : P.Regulated t L)
    (hw : ∀ y z u, P.Undo S e y z u → W y ≠ 0 → V z ≠ 0 →
      exp (P.cost h.subset t T L u) * (W y * V z) ≤ B u)
    (w : j.Tracks) :
    (P.setup w h.subset).Fibre t T (movementPrice P.wide L)
      (P.maximum t T (movementPrice P.wide L)) (P.rate T (movementPrice P.wide L)) e W V B w := by
  have hτ := hj.scale.clock.pos
  have hb := hj.scale.clock.side
  have hd := hj.scale.high
  refine ⟨P.exterior ..,?_,?_⟩
  · intro x y z ha
    have hy := ha.side₁
    have hz := ha.side₂
    simp only [setup,slicePair,sliceArm_labels] at hy hz
    have hs := short_of_support (P:=P) hτ hy hz
    exact ⟨_,h.managed hj hp hs hl (shares_home (fun _ _ ↦ rfl) ha.home)
      (hm.measured hb hd P.basic (F:=∅) (by simp) (fun _ _ ↦ rfl) ha.base)⟩
  intro x y z u ha
  have hy : P.first.withPins e P.one.labels y ≠ 0 :=
    pins_restrict (P:=P) (subset_union_left) ha.side₁
  have hz : P.second.withPins e P.two.labels z ≠ 0 :=
    pins_restrict (P:=P) (subset_union_right) ha.side₂
  have hr : P.Undo S e y z u := ⟨hy,hz,ha.back,
    fun i hi ↦ (ha.linked.first i hi).trans (ha.linked.reverse i hi).symm,
    fun i hi ↦ (ha.linked.second i hi).trans (ha.linked.reverse i hi).symm,
    ha.linked.kept₁,ha.linked.kept₂⟩
  refine ⟨_,h.managed hj hp (short_of_support hτ hy hz) hl
    (shares_home P.combined_outside.1 ha.linked.reverse) (hm.undo hb hd ha.back),
    ?_⟩
  rw [P.cost_eq]
  exact hw y z u hr ha.select₁ ha.select₂

theorem Contacts.double (h : P.Contacts S T)
    (hj : j.Prepared t P.wide T (movementPrice P.wide L))
    (hp : P.Steps) (hl : P.Local T) (hm : P.Regulated t L)
    (hb : ∀ u, 0 ≤ B u)
    (hw : ∀ y z u, P.Undo S e y z u → W y ≠ 0 → V z ≠ 0 →
      exp (P.cost h.subset t T L u) * (W y * V z) ≤ B u) :
    (𝔼 x, j.pinnedPath e P.old P.base x *
      j.score e P.one.labels P.proposal P.first W x *
      j.score e P.two.labels P.proposal P.second V x) ≤
      𝔼 u, B u * P.reverse.withPins e P.labels u := by
  rw [avg_redraw P.labels,avg_redraw P.labels (fun u ↦ B u * P.reverse.withPins e P.labels u)]
  refine expect_le_expect fun w _ ↦ ?_
  have hh := (h.fibre hj hp hl hm hw w).compare (P.setup_labels ..) hj.scale.clock.pos hb
  have he : (P.setup w h.subset).squareWeight e W V = fun x ↦
      j.pinnedPath e P.old P.base x * j.score e P.one.labels P.proposal P.first W x *
        j.score e P.two.labels P.proposal P.second V x := by
    funext x
    simp only [Transfer.squareWeight,setup,slicePair,sliceArm_labels,proposal]
  rw [he] at hh
  exact hh

end PathGrid.Pairing

end CoulombBEC
