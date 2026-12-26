module

public import CoulombBEC.TransferCap
public import CoulombBEC.LocalMotionCap

/-!
# Two-colour variational energy in the physical box
-/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory

namespace CoulombBEC

open scoped ComplexConjugate

variable {N : ℕ} {ℓ : ℝ} {J : Type} [Fintype J] [DecidableEq J] {P : J → J → ℝ}
    {A : Torus N → Fin N → ℝ} {R : Torus N → Fin N → J → ℝ}
    {f : J → ℝ} {X : Torus N} {W : Fin N → Fin N → ℝ}
    {U : Site → ℝ} {D : J → Site → ℂ} {L c C Z γ B δ u : ℝ}

def twins (D : J → Site → ℂ) : J ⊕ J → Site → ℂ := Sum.elim D D

def cloudPair (D : J → Site → ℂ) (U : Site → ℝ) (X : Torus N)
    (i j : Fin N) := readPair (twins D) U (site X i) (site X j)

def cloudRow (D : J → Site → ℂ) (U : Site → ℝ) (X : Torus N)
    (i : Fin N) (v : Decision J) (y : J) :=
  readPair (twins D) U (site X i) 0 v (some (.inl y))

omit [Fintype J] [DecidableEq J] in
theorem twins_trial (hd : ∀ y, SiteTrial ℓ c (D y)) (w : J ⊕ J) :
    SiteTrial ℓ c (twins D w) := by cases w <;> exact hd _

omit [Fintype J] [DecidableEq J] in
theorem cloudPair_symm (hd : ∀ y, SiteTrial ℓ c (D y)) (hu : Integrable U volume)
    (he : ∀ z, U (-z) = U z) (X : Torus N) (i j : Fin N) (v w : Decision J) :
    cloudPair D U X i j v w = cloudPair D U X j i w v :=
  readPair_swap (fun y ↦ (twins_trial hd y).cont) hu he _ _ _ _

theorem choice_fee (n : TapFamily ℓ P f A R)
    (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2) (X : Torus N) (c : ℝ) :
    ∑ i, ∑ v, relocationFee c v * movedLaw P f A R L X i v =
      c * moveFactor L * placedMass f (nodeAt P f A R X) := by
  rw [← n.squared,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hh : ∑ v, movedLaw P f A R L X i v = 1 := (n.valid ht i).total X
  have he : movedLaw P f A R L X i none = 1 - moveFactor L * labelAt P f A R i X ^ 2 :=
    same_stay (R:=fun Y ↦ R Y i) (Q:=deliverAt P f A R) (n.mark_le ht i X)
  rw [Fintype.sum_option,he] at hh
  rw [Fintype.sum_option]
  simp only [relocationFee,Option.elim,zero_mul,zero_add,← mul_sum]
  linarith only [congrArg (c * ·) hh]

theorem TapFamily.pair_cost (n : TapFamily ℓ P f A R)
    (ht : ∀ Y i, moveFactor L * A Y i ^ 2 ≤ 1/2)
    (hd : ∀ y, SiteTrial ℓ c (D y)) (hu : Integrable U volume) (he : ∀ z, U (-z) = U z)
    {d e : ℝ} (hd' : 0 ≤ d) (hC : 0 ≤ C)
    (hc : RowControl P (cloudRow D U X) (R X) (nodeAt P f A R X) C d Z)
    (hg : ∀ i j, i ≠ j → draw (R X i) (fun v ↦ cloudPair D U X i j v none) ≤
      U (relativeSite i j X) + (e-γ*W i j))
    (hv : ∀ i j, i ≠ j → ∀ v, draw (R X j) (cloudPair D U X i j v) ≤
      cloudPair D U X i j v none + e) :
    let H := nodeAt P f A R X
    let F := placedMass f H
    let m := fun i ↦ labelAt P f A R i X
    rowInteraction (cloudPair D U X) (movedLaw P f A R L X) (movedLaw P f A R L X) ≤
      (∑ i, ∑ j ∈ univ.erase i, U (relativeSite i j X)) +
      2 * (↑(N-1) * e * moveFactor L) * F - γ * moveFactor L * markedLoad W m +
        2 * (-↑N * Z + d*C*(∑ i, tapValue (R X) H i) + (2*C + d*C*moveFactor L)*F) := by
  have hh (i) : Ticket (localMotion L (labelAt P f A R i X) (R X i)) :=
    local_ticket (n.mark_le ht i X) ((n.net X).mass i)
  have ha := local_pair_sum (H:=cloudPair D U X) L e γ W hh hg hv
  have hb := n.change_cap (H:=cloudPair D U X) (K:=cloudRow D U X) ht (cloudPair_symm hd hu he X) (fun _ _ _ _ ↦ rfl)
    (fun _ _ _ _ ↦ rfl) hc hd' hC
  rw [Fintype.card_fin,n.squared] at ha
  rw [Fintype.card_fin] at hb
  exact hb.trans (add_le_add ha le_rfl)

end CoulombBEC
