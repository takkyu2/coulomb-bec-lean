module

public import CoulombBEC.TransportChange

/-!
# Interaction cost of net transport tested at each label
-/

@[expose] public section
noncomputable section
open Finset

namespace CoulombBEC

variable {J : Type} [Fintype J]

theorem Ticket.moved_bound {p : Decision J → ℝ} (hp : Ticket p)
    {G : Decision J → ℝ} {s u a c : ℝ} (hs : p none = 1-s) (ha : 0 ≤ a)
    (hg : G none ≤ u+a) (hm : ∀ w, G (some w) ≤ u+c) :
    ticketAvg p G ≤ u+a+c*s := by
  have hh := hp.mass
  rw [Fintype.sum_option,hs] at hh
  rw [ticketAvg,Fintype.sum_option]
  have he := sum_le_sum (s:=univ) fun w _ ↦
    mul_le_mul_of_nonneg_right (hm w) (hp.nonneg (some w))
  rw [← mul_sum] at he
  have hj := mul_le_mul_of_nonneg_right hg (hp.nonneg none)
  have ht : (∑ w, p (some w)) = s := by linarith only [hh]
  have hs' : 0 ≤ s := ht ▸ sum_nonneg fun w _ ↦ hp.nonneg (some w)
  rw [ht] at he
  rw [hs] at hj ⊢
  linarith only [he,hj,mul_nonneg ha hs']

variable {N : ℕ} {ℓ : ℝ} {I : Type} [Fintype I]
    {P : J → J → ℝ} {f : J → ℝ} {A : Torus N → I → ℝ} {R : Torus N → I → J → ℝ}
variable [DecidableEq J] {B L : ℝ} {X : Torus N} {m : I → ℝ}
variable [DecidableEq I] {H : I → I → Decision J → Decision J → ℝ}
    {K : I → Decision J → J → ℝ} {d Z C : ℝ}

structure RowControl (P : J → J → ℝ) (K : I → Decision J → J → ℝ)
    (r : I → J → ℝ) (h : J → ℝ) (C d Z : ℝ) : Prop where
  bounded : ∀ i v y, |K i v y| ≤ C
  point : ∀ i, ∑ y, h y * networkL P (K i none) y ≤ -Z + d*C*tapValue r h i
  cloud : ∀ i w, ∑ y, h y * networkL P (K i (some w)) y ≤ -Z + d*C

namespace TapFamily
variable (n : TapFamily ℓ P f A R)
include n

theorem one_change (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (hl : ∀ i j v y, H i j v (some (.inl y)) = K i v y)
    (hr : ∀ i j v y, H i j v (some (.inr y)) = K i v y)
    (hc : RowControl P K (R X) (nodeAt P f A R X) C d Z)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (i : I)
    {p : Decision J → ℝ} (hp : Ticket p)
    (hs : p none = 1 - moveFactor L * labelAt P f A R i X ^ 2) :
    ticketAvg p (rowChange H (movedLaw P f A R L X) (nearbyLaw P f A R L X) i) ≤
      -Z + d*C*tapValue (R X) (nodeAt P f A R X) i +
      (2*C + d*C*moveFactor L)*labelAt P f A R i X^2 := by
  have he (v) := n.no_self (G:=fun j ↦ H i j v) (k:=K i v) ht
    (fun j ↦ hl i j v) (fun j ↦ hr i j v) (hc.bounded i v) X i
  have hn : 0 < tapValue (R X) (nodeAt P f A R X) i := ((n.net X).tap_bounds i).1
  refine (hp.moved_bound (G:=rowChange H (movedLaw P f A R L X) (nearbyLaw P f A R L X) i)
    (u:=-Z+2*C*labelAt P f A R i X^2) (c:=d*C) hs
    (mul_nonneg (mul_nonneg hd hC) hn.le) ?_ ?_).trans (le_of_eq (by ring))
  · unfold rowChange
    exact (he none).trans (by linarith only [hc.point i])
  · intro w
    unfold rowChange
    exact (he (some w)).trans (by linarith only [hc.cloud i w])

end TapFamily

theorem TapFamily.change_cap (n : TapFamily ℓ P f A R)
    (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (hs : ∀ i j v w, H i j v w = H j i w v)
    (hl : ∀ i j v y, H i j v (some (.inl y)) = K i v y)
    (hr : ∀ i j v y, H i j v (some (.inr y)) = K i v y)
    (hc : RowControl P K (R X) (nodeAt P f A R X) C d Z)
    (hd : 0 ≤ d) (hC : 0 ≤ C) :
    rowInteraction H (movedLaw P f A R L X) (movedLaw P f A R L X) ≤
      rowInteraction H (nearbyLaw P f A R L X) (nearbyLaw P f A R L X) +
        2 * (-↑(Fintype.card I)*Z + d*C*(∑ i, tapValue (R X) (nodeAt P f A R X) i) +
          (2*C + d*C*moveFactor L)*placedMass f (nodeAt P f A R X)) := by
  have h1 (i) : Ticket (movedLaw P f A R L X i) :=
    Ticket.squares (p:=fun j ↦ allocate P f A R L i j X) ((n.valid ht i).total X)
  have h2 (i) : Ticket (nearbyLaw P f A R L X i) :=
    local_ticket (n.mark_le ht i X) ((n.net X).mass i)
  have h3 (i) := n.one_change ht hl hr hc hd hC i (h1 i)
    (same_stay (R:=fun Y ↦ R Y i) (Q:=deliverAt P f A R) (n.mark_le ht i X))
  have h4 (i) := n.one_change ht hl hr hc hd hC i (h2 i) rfl
  refine (rowInteraction_le hs h3 h4).trans (le_of_eq ?_)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,n.squared]
  ring

end CoulombBEC
