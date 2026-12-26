module

public import CoulombBEC.RelayTariff

/-!
# Actual price bound at the reconstructed path, before averaging over the relay choices
-/

@[expose] public section
noncomputable section
open Finset Real

namespace CoulombBEC

open scoped BigOperators

namespace PathGrid

open Curve

variable {b : Box} {τ D T : ℝ} {m : ℕ} {P Q : Curve b D m}
  {s t : Finset (Fin b.N)} {j : PathGrid b τ} {o u : j.Point}

variable {I S U : Finset (Fin b.N)} {L : ℝ} {C : Fin b.N → ℝ}

variable {X : j.Pairing} {l : Fin b.N → ℕ}

namespace Pairing

theorem six_sum {a b c d e f p z : ℝ} (ha : a ≤ z) (hb : b ≤ z) (hc : c ≤ z)
    (hd : d ≤ z) (he : e ≤ z) (hf : f ≤ z) :
    fullLoss a b c d e f p ≤ 6*z+p := by
  unfold fullLoss
  linarith

theorem Routed.total (h : X.Routed P Q l) (hl : 1 < b.side/2)
    (ht : 1 ≤ T) (hτ : 0 < τ) (F : Finset Space) (L : ℝ) (w : j.Tracks) :
    let r := bringHome X.reverse.terminal w
    let R := X.rate T (movementPrice X.wide L)
    let C := X.tariff F R r
    X.cost (X.strip_sub P Q l (widthCut D T)) F T L w ≤
      relayConstant D T / b.density * (P.score Q + ∑ i ∈ X.strip P Q l (widthNear D T), C i)
      + ∑ i ∈ X.one.affected X.two, C i := by
  intro r R C
  have hr : 1 ≤ R := transferRate_one ..
  have hn (G : j.Layout) (i) : 0 ≤ G.allow F R r i :=
    zero_le_one.trans (allowed_one hτ hr G F r i)
  have he (i) := dominated hτ hr X F r i
  have hc : ∀ i, 1 ≤ C i := fun i ↦ (he i).1
  have h₁ : X.localCap P Q l T (X.first.allow F R r) ≤ X.localCap P Q l T C :=
    cap_mono ht fun i ↦ (he i).2.1
  have h₂ : X.localCap P Q l T (X.second.allow F R r) ≤ X.localCap P Q l T C :=
    cap_mono ht fun i ↦ (he i).2.2.1
  have h₃ : X.localCap P Q l T (X.proposal.allow F R r) ≤ X.localCap P Q l T C :=
    cap_mono ht fun i ↦ (he i).2.2.2.1
  have h₄ : X.localCap P Q l T (X.reverse.allow F R r) ≤ X.localCap P Q l T C :=
    cap_mono ht fun i ↦ (he i).2.2.2.2
  refine le_trans ?_ (add_le_add_left (cap_collapse (X:=X) (P:=P) (Q:=Q) (l:=l) ht hc) _)
  exact six_sum ((h.left hl ht (hn X.first) (.inr rfl)).trans h₁)
    ((h.left hl ht (hn X.proposal) (.inl rfl)).trans h₃)
    ((h.right hl ht (hn X.second) (.inr rfl)).trans h₂)
    ((h.right hl ht (hn X.proposal) (.inl rfl)).trans h₃)
    ((h.joint hl ht (hn X.proposal) (.inl rfl)).trans h₃)
    ((h.joint hl ht (hn X.reverse) (.inr rfl)).trans h₄)

end Pairing

end PathGrid

end CoulombBEC
