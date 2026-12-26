module

public import CoulombBEC.LocalAssignments

/-!
# Analytic conditions for a pair of accepted routes from their short tracks
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid.Pairing

variable {b : Box} {τ T K e : ℝ} {j : PathGrid b τ} {P : j.Pairing}
    {t : Finset Space} {r : j.Path} {S : Finset (Fin b.N)}
    {w y z : j.Tracks}

structure Short (P : j.Pairing) : Prop where
  left : ∀ i ∈ P.one.labels, P.first.reachable i
  right : ∀ i ∈ P.two.labels, P.second.reachable i

theorem short_of_support (hτ : 0 < τ)
    (hp : P.first.withPins e P.one.labels y ≠ 0)
    (hq : P.second.withPins e P.two.labels z ≠ 0) : P.Short :=
  ⟨fun _ hi ↦ Layout.reaches hτ hp hi,fun _ hi ↦ Layout.reaches hτ hq hi⟩

theorem pins_restrict {L : j.Layout} {U : Finset (Fin b.N)}
    (hsub : U ⊆ P.labels) (hy : L.withPins e P.labels y ≠ 0) :
    L.withPins e U y ≠ 0 := by
  refine mul_ne_zero (left_ne_zero_of_mul hy) ?_
  rw [bundle_eq,flag_yes (fun i hi ↦ Layout.active hy (hsub hi))]
  exact one_ne_zero

theorem Short.changed (h : P.Short) (hp : P.Steps)
    {A : Relay (Fin b.N)} {a : j.Vertex} {z : Site}
    (ha : ∀ i ∈ A.labels, (P.change A a z).reachable i) {i : Fin b.N} (hi : i ∈ P.labels) :
    (P.change A a z).reachable i := by
  by_cases he : i ∈ A.labels
  · exact ha i he
  have hm := P.unchanged he a z
  rw [Layout.reachable,hm.1,hm.2.1,hm.2.2]
  exact hp.base h.left h.right hi

def rate (P : j.Pairing) (T K : ℝ) := transferRate P.wide T K τ
def maximum (P : j.Pairing) (t : Finset Space) (T K : ℝ) := scaleBound b t (P.rate T K)

theorem Contacts.managed (h : P.Contacts S T) (hJ : j.Prepared t P.wide T K)
    (hp : P.Steps) (hv : P.Short) (hl : P.Local T)
    (he : j.Shares P.labels r (bringHome P.base w)) (hm : P.Measured t K r) :
    (P.setup w h.subset).Managed t T K (P.maximum t T K) (P.rate T K) r := by
  have localize (L : j.Layout) (hh : P.Assignment L)
      (hr : ∀ i ∈ P.labels, L.reachable i) :
      Localized (P.setup w h.subset).env L S t T K (P.maximum t T K) (P.rate T K) r :=
    hJ.localize h.subset hh.width he (fun i hi ↦ hr i (h.subset hi))
      (fun _ hi ↦ hh.covers hl (h.subset hi)) (fun _ hi ↦ hh.measure hm (h.subset hi))
  exact ⟨h.valid w, localize P.proposal P.basic (fun _ hi ↦ hp.base hv.left hv.right hi),
    localize P.first P.left (fun _ hi ↦ hv.changed hp (A:=P.one) (a:=P.a) (z:=P.z) hv.left hi),
    localize P.second P.right (fun _ hi ↦ hv.changed hp (A:=P.two) (a:=P.c) (z:=P.w) hv.right hi),
    localize P.reverse P.back (fun _ hi ↦ hp.back hv.left hv.right hi)⟩

end PathGrid.Pairing

end CoulombBEC
