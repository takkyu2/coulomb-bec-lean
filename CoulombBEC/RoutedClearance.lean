module

public import CoulombBEC.Neighbors

/-!
# Price of any layout with the two specified retained groups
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

theorem Routed.cross (h : X.Routed P Q l) (ht : 0 < T) (C : Fin b.N → ℝ)
    (hs : s ⊆ X.one.labels) (hu : t ⊆ X.two.labels)
    (ha : ∀ i ∈ s, o i = X.base i ∨ o i = X.first.terminal i)
    (hb : ∀ k ∈ t, o k = X.base k ∨ o k = X.second.terminal k)
    (he : ∀ i ∈ s, ∀ k ∈ t, i ∉ X.strip P Q l (widthCut D T) ∨ k ∉ X.strip P Q l (widthCut D T)) :
    (∑ i ∈ s, ∑ k ∈ t, j.toll T C o X.base i k) ≤ lineCost D T * P.score Q := by
  have hu₁ : Follows X.one X.base X.a s o := fun i hi hn ↦
    (changed_at (u:=X.base) (t:=X.one.tag) (a:=X.a) (ha i hi)).resolve_left hn
  have hu₂ : Follows X.two X.base X.c t o := fun i hi hn ↦
    (changed_at (u:=X.base) (t:=X.two.tag) (a:=X.c) (hb i hi)).resolve_left hn
  refine (h.one.kept Q hs hu₁).total (h.two.kept P hu hu₂) h.along ht C ?_
  intro i hi k hk hv
  have hw := (h.contacts ht).cover i (hs hi) k (hu hk) (he i hi k hk) _ (ha i hi) _ (hb k hk)
  rw [touch,flag,ite_eq_left hv] at hw
  exact one_ne_zero hw

def localCap (X : j.Pairing) (P Q : Curve b D m) (l : Fin b.N → ℕ)
    (T : ℝ) (C : Fin b.N → ℝ) :=
  clearCap D T (2*tubeSum D) (P.score Q) (X.strip P Q l (widthCut D T)).card
    (∑ i ∈ X.strip P Q l (widthNear D T), C i) / b.density

theorem Routed.clear (h : X.Routed P Q l) (hl : 1 < b.side/2) (ht : 1 ≤ T)
    (hc : ∀ i, 0 ≤ C i) (ho : X.Allowed o)
    (hs : S ⊆ X.strip P Q l (widthCut D T)) (hu : s ∪ t ⊆ X.labels)
    (he : (∑ i ∈ s, ∑ k ∈ t, j.toll T C o X.base i k) ≤ lineCost D T * P.score Q) :
    j.clearance T C s t S o X.base ≤ X.localCap P Q l T C :=
  (h.ambient ho).clear hl ht hc (strip_mono (cut_near P.pace (zero_lt_one.trans_le ht)))
    (strip_sub ..) (h.neighbors ho T) hs hu he

end Pairing

end PathGrid

end CoulombBEC
