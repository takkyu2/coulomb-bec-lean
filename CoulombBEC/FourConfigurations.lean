module

public import CoulombBEC.BridgeGroups
public import CoulombBEC.ConditionalTest

/-!
# Endpoint data for the proposal, the two replacements, and their reverse
-/

@[expose] public section
noncomputable section
open Finset Filter Topology Real

namespace CoulombBEC

open scoped BigOperators

variable {α : Type} [DecidableEq α]

structure Arm (α : Type) where
  kept : Finset α
  alone : Finset α
  fixed : Finset α

def Arm.labels (a : Arm α) := a.kept ∪ a.alone

structure SelectionPair (α : Type) [DecidableEq α] where
  first : Arm α
  second : Arm α
  all : Finset α
  alone : Finset α
  side₁ : all = first.fixed ∪ first.kept ∪ first.alone
  side₂ : all = second.fixed ∪ second.kept ∪ second.alone
  whole : all = first.kept ∪ second.kept ∪ alone

namespace PathGrid

variable {b : Box} {τ T : ℝ} {j : PathGrid b τ}

structure BridgeData (j : PathGrid b τ) where
  terminal : j.Point
  law : Fin b.N → j.Track → ℝ
  price : Fin b.N → ℝ

namespace BridgeData

variable (D : j.BridgeData)

def lawOn (I : Finset (Fin b.N)) (u : j.Point) :=
  j.groupWeight I D.terminal u D.law

def reserve (S : Finset (Fin b.N)) := j.tagMass S D.law

def same (P : j.BridgeData) (I : Finset (Fin b.N)) :=
  (∀ i ∈ I, D.terminal i = P.terminal i) ∧ (∀ i ∈ I, D.law i = P.law i)

theorem same.eq {D P : j.BridgeData} {I : Finset (Fin b.N)} (h : D.same P I) (u : j.Point) :
    D.lawOn I u = P.lawOn I u := j.group_eq I u h.1 h.2

theorem uses (I : Finset (Fin b.N)) (u : j.Point) : Uses I (D.lawOn I u) :=
  j.group_uses I _ _ _

def along (T : ℝ) (a : Arm (Fin b.N)) :=
  j.Chamber T a.fixed a.kept a.alone D.terminal D.law D.price

def both (T : ℝ) (p : SelectionPair (Fin b.N)) :=
  j.Chamber T p.first.kept p.second.kept p.alone D.terminal D.law D.price

def oneLoss (T : ℝ) (u : j.Point) (a : Arm (Fin b.N)) :=
  j.clearance T D.price a.fixed a.kept a.alone D.terminal u

def bothLoss (T : ℝ) (u : j.Point) (p : SelectionPair (Fin b.N)) :=
  j.clearance T D.price p.first.kept p.second.kept p.alone D.terminal u

def priceSquare (P Q Z : j.BridgeData) (T : ℝ) (u : j.Point)
    (p : SelectionPair (Fin b.N)) (l : ℝ) :=
  fullLoss (P.oneLoss T u p.first) (D.oneLoss T u p.first)
    (Q.oneLoss T u p.second) (D.oneLoss T u p.second)
    (D.bothLoss T u p) (Z.bothLoss T u p) l

def matchedMass (P Q Z : j.BridgeData) (p : SelectionPair (Fin b.N)) (l : ℝ) :=
  D.reserve p.alone * P.reserve p.first.alone * Q.reserve p.second.alone ≤
    exp l * (D.reserve p.first.alone * D.reserve p.second.alone * Z.reserve p.alone)

end BridgeData

structure Four (T : ℝ) (p : SelectionPair (Fin b.N)) (D P Q Z : j.BridgeData) : Prop where
  open₁ : D.along T p.first
  open₂ : D.along T p.second
  proposed : D.both T p
  changed₁ : P.along T p.first
  changed₂ : Q.along T p.second
  reverse : Z.both T p
  fixed₁ : P.same D p.first.fixed
  fixed₂ : Q.same D p.second.fixed
  kept₁ : P.same Z p.first.kept
  kept₂ : Q.same Z p.second.kept

end PathGrid

end CoulombBEC
